"""Public Aadhaar Library catalogue job. Python 3.11+, no external dependencies."""
import random, sys
import argparse, concurrent.futures, datetime as dt, gzip, hashlib, html, http.client
import io, ipaddress, json, os, re, socket, ssl, threading, time, urllib.robotparser
from collections import Counter, defaultdict
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit, urljoin, parse_qsl, unquote
from xml.etree import ElementTree as ET
from email.utils import parsedate_to_datetime

IST = dt.timezone(dt.timedelta(hours=5,minutes=30))
def now(): return dt.datetime.now(IST).isoformat(timespec="seconds")
DAY=now()[:10]
NAME='AadhaarLibrary'
AGENT=NAME+'/3.0 (public notices; +https://github.com/'+os.environ.get('GITHUB_REPOSITORY','public/aadhaar-library')+')'
CONTEXT=ssl.create_default_context()
T=Path('index.html').read_text(encoding='utf-8')
def decode(key): return json.loads(re.search('^const '+key+r'=(.*);$',T,re.M)[1])
def js(obj): return json.dumps(obj,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('\u2028',r'\u2028').replace('\u2029',r'\u2029')
BASE=decode('DATA')
SEED=decode('DAILY')
PRIOR=Path('updates.json')
def read(): return json.loads(PRIOR.read_text('utf8')) if PRIOR.exists() else SEED
def norm(s):return re.sub(r'\s+',' ',html.unescape(s or '')).strip()
def govt(host):return bool(re.fullmatch(r'(?=.{3,253}$)(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+(gov|nic)\.in',host) or host in ('sansad.in','elibrary.sansad.in'))
def root(host):return host.removeprefix('www.')
def host(url):return urlsplit(url).hostname or ''
def domain(url):return root(host(url))
def permitted(url):
    try:
        u=urlsplit(url)
        return (u.scheme=='https' and u.netloc==u.hostname and u.hostname and all(ord(c)>32 and ord(c)!=127 for c in url) and govt(u.hostname or '') and len(url)<750
                and not re.search(r'[\s\\<>"\x00-\x1f]|(?:token|passw|authkey|sessionid|saml|redirect|returnurl|phone=|email=|login|logout|javascript:|@)|(?:\d[ -]?){12}',unquote(unquote(url)),re.I))
    except (TypeError,ValueError):return False
def resolve(src,u):
    try:
        u=urljoin(src,html.unescape(u).strip()).split('#')[0]
        same=domain(src)==domain(u)
        if not same and (domain(src),domain(u)) not in {('indiacode.nic.in','indiacode.gov.in'),('sci.gov.in','cdnbbsr.s3waas.gov.in'),('uidai.gov.in','backend.uidai.gov.in'),('sci.gov.in','api.sci.gov.in'),('dopt.gov.in','documents.doptcirculars.nic.in'),('doptcirculars.nic.in','documents.doptcirculars.nic.in')}: return ''
        if u.startswith('http://'):u='https://'+u[7:]
        return u if permitted(u) and u!=src else ''
    except (ValueError,TypeError):return ''
def sensitive(t):
    return bool(re.search(r'\b(?:beneficiar(?:y|ies)|pensioners|students?|residents?|applicants?)\b.{0,60}(?:aadha+r|adha+r)|(?:aadha+r|adha+r).{0,65}(?:beneficiar(?:y|ies)|pensioners|applicants?)\b|(?:list|detail[s]?) of (?:inactive|unseeded|invalid|unlinked)|[\u0966-\u096f]{10,}|[\d]{4}[- .]+[\d]{4}[- .]+[\d]{4}',t,re.I))
def title_ok(t):
    return 5<=len(t)<=290 and not re.search(r'[<>@\x00-\x1f\u202a-\u202e\u2066-\u2069]|https?:|(?:\d[ .-]?){10}|(?:enter|share|provide|submit) (?:your )?(?:aadha+a?r number|OTP)|sign in|log ?in|password|screen reader|skip to|^(\W|\d)*$',t,re.I)
def relevant(s):return bool(re.search(r'\b(?:aadha+r|adha+r|uidai|aebas|aeps)\b|unique identification authority of india|आधार(?:\s*(?:कार्ड|संख्या|क्रमांक|प्रमाण|पंजी|नामांकन|सेवा|अपडेट|लिंक|सीड|सक्षम|आधारित|अधिनियम|नम्बर|नंबर|सत्यापन|संशोधन)|$)|यूआईडीएआई|आधारशी|ஆதார்|ఆధార్|ಆಧಾರ್|આધાર કાર્ડ|ਆਧਾਰ ਕਾਰਡ|আধার|ଆଧାର|ആധാർ',s,re.I))
def source_list(old):
    rows={root(r[1]):r[1] for r in BASE['directory']['list']}
    for r in old.get('items',[]):
        if r.get('dir') and permitted(r['url']): rows.setdefault(domain(r['url']),host(r['url']))
    if not (len(rows)>=3257 and all(govt(h) for h in rows.values())): raise ValueError('Directory incomplete, refusing partial publication')
    return sorted(rows.values())
class Skip(Exception):pass
def address(h):
    # Pin the TLS connection to a checked public address. Never follow arbitrary links.
    ips=socket.getaddrinfo(h,443,socket.AF_INET,socket.SOCK_STREAM)
    allowed=[i[4][0] for i in ips if ipaddress.ip_address(i[4][0]).is_global and not ipaddress.ip_address(i[4][0]).is_multicast]
    if not allowed:raise Skip('unreachable')
    return list(dict.fromkeys(allowed))[:2]
class PublicTLS(http.client.HTTPSConnection):
    def connect(self):
        deadline=time.monotonic()+self.timeout
        last=None
        ips=address(self.host)
        for pos,ip in enumerate(ips):
            left=deadline-time.monotonic()
            if left<=0:raise TimeoutError()
            try:
                with socket.create_connection((ip,443),left/(len(ips)-pos)) as s:
                    self.sock=CONTEXT.wrap_socket(s,server_hostname=self.host)
                    self.sock.settimeout(self.timeout)
                    return
            except ssl.SSLError:raise
            except OSError as e:last=e
        raise last or TimeoutError()
def request(url,timeout,limit):
    if not permitted(url):raise Skip('outside scope')
    u=urlsplit(url); c=PublicTLS(u.hostname,timeout=timeout,context=CONTEXT)
    try:
        c.request('GET',u.path+('?' + u.query if u.query else ''),headers={'User-Agent':AGENT,'Accept':'text/html,application/xhtml+xml,application/rss+xml,application/xml,application/json,text/plain,*/*;q=0.2','Accept-Encoding':'gzip, identity','Connection':'close'})
        r=c.getresponse()
        if r.status!=200:return r.status,r.getheader('location') or '',''
        typ=(r.getheader('Content-Type') or '').lower()
        if 'application/pdf' in typ: return 200,typ,'PDF' if r.read(5)==b'%PDF-' else ''
        if not any(x in typ for x in ['text/','xml','json']) and typ:raise Skip('unsupported response')
        raw=r.read(limit+1)
        if len(raw)>limit:raise Skip('size limit')
        if r.getheader('Content-Encoding','').lower()=='gzip':
            raw=gzip.GzipFile(fileobj=io.BytesIO(raw)).read(limit+1)
        if len(raw)>limit:raise Skip('size limit')
        return 200,typ,raw.decode('utf-8-sig','replace')
    finally:c.close()
def reason(err):
    if isinstance(err,Skip):return str(err)
    if isinstance(err,ssl.SSLError):return 'TLS unavailable'
    if isinstance(err,TimeoutError):return 'timeout'
    return 'unreachable'
locks=defaultdict(threading.Lock);robots={};after={}
def rules(url,timeout):
    h=host(url)
    if h in robots:return robots[h]
    u='https://'+h+'/robots.txt'
    for _ in range(6):
        code,info,raw=request(u,timeout,512000)
        if code in (301,302,303,307,308):
            u=resolve(u,info)
            if not u:raise Skip('robots redirect outside scope')
            continue
        # RFC 9309 section 2.3.1.3. A missing robots file does not mean
        # a missing page. Explicit disallows, rate limits and server errors still stop access.
        # 4xx here describes /robots.txt, not the requested homepage.
        # Never relax an actual URL refusal, a parsed exclusion, auth or throttling.
        if code in (204,400,403,404,410):raw=''
        elif code!=200:raise Skip('robots HTTP '+str(code))
        if code==200 and re.search(r'<(?:html|!doctype)\b',raw,re.I):
            if re.search('CAPTCHA|access denied|blocked|verify you',raw,re.I):raise Skip('access restricted')
            raw=''
        rp=urllib.robotparser.RobotFileParser()
        rp.parse(raw.splitlines())
        robots[h]=rp
        return rp
    raise Skip('robots redirect limit')
def load(url,special=False,timeout=None):
    timeout=timeout or (15 if special else 10)
    for _ in range(5):
        if not permitted(url):raise Skip('outside scope')
        h=host(url)
        with locks[h]:
            rp=rules(url,timeout)
            if not rp.can_fetch(NAME,url):raise Skip('robots exclusion')
            delay=rp.crawl_delay(NAME) or 1
            if delay>15:raise Skip('deferred by policy')
            pause=after.get(h,0)-time.monotonic()
            if pause>0:time.sleep(pause)
            after[h]=time.monotonic()+delay
            code,info,raw=request(url,timeout,5000000 if special else 3500000)
        if code in (301,302,303,307,308):
            url=resolve(url,info)
            if not url:raise Skip('redirect outside scope')
            continue
        if code!=200:raise Skip('HTTP '+str(code))
        if re.search(r'<title[^>]*>[^<]*(?:bad gateway|site suspended|service unavailable|server error|error 5\d\d|\b404\b|access forbidden|security check|account suspended|domain expired)',raw,re.I):raise Skip('access restricted')
        if re.search(r'<title[^>]*>[^<]*(?:captcha|forbidden|request rejected|not found|access denied|just a moment|site under maintenance|attention required|error 4\d\d|blocked)',raw,re.I) or ('<html' in raw.lower() and len(raw)<3500 and re.search(r'cloudflare|verify you are human|enable javascript|request rejected|captcha',raw,re.I)):raise Skip('access restricted')
        return url,raw
    raise Skip('redirect limit')

class Page(HTMLParser):
    def __init__(self,raw):
        super().__init__(convert_charrefs=True)
        self.links=[];self.words=[];self.ignore=0;self.a=None;self.row=[]
        self.feed(raw);self.close()
    def handle_starttag(self,tag,attrs):
        if tag in ('style','script','template','noscript'):self.ignore+=1
        if self.ignore:return
        if tag in ('tr','article','li'):self.row=[]
        if tag=='a':
            d=dict(attrs);self.a=(d.get('href') or '',d.get('title') or d.get('aria-label') or '',[])
        if tag=='img' and self.a:self.a[2].append(dict(attrs).get('alt') or '')
    def handle_endtag(self,tag):
        if tag in ('style','script','template','noscript'):self.ignore=max(0,self.ignore-1)
        if tag=='a' and self.a:
            href,title,p=self.a
            txt=norm(' '.join(p))
            if len(txt)<6 and title:txt=norm(title)
            self.links.append((txt,href,norm(' '.join(self.row[-6:]))))
            self.a=None
    def handle_data(self,s):
        if self.ignore:return
        x=norm(s)
        if x:
            self.words.append(x);self.row.append(x)
            if self.a:self.a[2].append(x)
def parse_home(url,raw):
    if not re.search(r'<(?:html|head|[aA]\s+)',raw,re.I):raise Skip('unsupported response')
    p=Page(raw)
    if len(p.words)<5 or len(p.links)<2:raise Skip('no readable links')
    if re.search(r'^(?:log[ -]?in|sign in|please verify you are human|request rejected|access denied|access forbidden|temporarily unavailable|domain for sale|website under construction)\b',' '.join(p.words[:4]),re.I):raise Skip('access restricted')
    if not any(t and u and not u.lower().startswith(('#','javascript:','mailto:','tel:')) for t,u,_ in p.links):raise Skip('no readable links')
    out={}
    for t,u,_ in p.links:
        if title_ok(t) and relevant(t) and not sensitive(t):
            link=resolve(url,u)
            if link and not re.search('download your|verify your|link your|sign up|check status|generate otp',t,re.I):
                out.setdefault(link,(t,link,''))
    return list(out.values())[:15]
def scan_home(h,retry=False):
    try:
        url,raw=load('https://'+h+'/',timeout=19 if retry else 10)
        return 'read',parse_home(url,raw),url
    except Exception as ex:
        status=reason(ex)
    # Only check an equivalent public web name on transport failure.
    # Never try another name for a denied request or a robots restriction.
    base=root(h)
    if retry and status in ('timeout','unreachable') and base.count('.')==2:
        alt=base if base!=h else 'www.'+base
        try:
            url,raw=load('https://'+alt+'/',timeout=9)
            return 'read',parse_home(url,raw),url
        except Exception:
            pass
    return status,[],''

RETRYABLE={'timeout','unreachable','HTTP 500','HTTP 502','HTTP 503','HTTP 504','robots HTTP 500','robots HTTP 502','robots HTTP 503','robots HTTP 504'}
SHARDS=8
def collect(hosts,workers):
    results={}
    def batch(names,retry):
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            tasks={pool.submit(scan_home,h,retry):h for h in names}
            for task in concurrent.futures.as_completed(tasks):
                results[tasks[task]]=task.result()
    batch(hosts,False)
    retry=[h for h,(status,_,_) in results.items() if status in RETRYABLE]
    if retry:
        time.sleep(3)
        batch(retry,True)
    print('Sites',len(results),'retried',len(retry),'read',sum(x[0]=='read' for x in results.values()),flush=True)
    return results
def shard(old,i):
    if i not in range(SHARDS):raise ValueError('Invalid shard')
    hosts=source_list(old)
    random.Random(2026).shuffle(hosts)
    started=now()
    rows=collect(hosts[i::SHARDS],15)
    Path('part-%d.json'%i).write_text(js(dict(started=started,rows=rows)),encoding='utf8')

# Each fallback is an official listing or a named reference. A reference never
# counts as a working feed. A readable feed can legitimately return zero matches.
FEEDS=[
 ('PIB','Press release','pib',['https://pib.gov.in/RssMain.aspx?ModId=6&Lang=1&Regid=1','https://www.pib.gov.in/AllReleasem.aspx?lang=1&reg=1','https://www.pib.gov.in/AllRelease.aspx?lang=1&reg=46']),
 ('Delhi Police','Gazette','police',['https://www.delhipolice.gov.in/Gazette','https://delhipolice.gov.in/Gazette','https://kpkb.delhipolice.gov.in/Gazette','https://delhipolice.mha.gov.in/Gazette']),
 ('India Code','Act','law',['https://indiacode.gov.in/server/api/discover/search/objects?query=Aadhaar&size=40','https://www.indiacode.nic.in/handle/123456789/2160','https://indiacode.gov.in/server/api/core/bitstreams/afb4d7e0-3925-4b37-b1d0-e1398b13e939/content']),
 ('Parliament of India','Parliament','parl',['https://elibrary.sansad.in/server/api/discover/search/objects?query=Aadhaar&size=40&sort=dc.date.issued,desc','https://elibrary.sansad.in/search?query=Aadhaar','https://elibrary.sansad.in/items/551dc9cc-9c6f-48ea-ae94-b17a4afdf8e2/full','https://sansad.in/getFile/annex/270/AU1159_ZCJRbI.pdf?source=pqars']),
 ('TRAI','Technology','trai',['https://trai.gov.in/notifications/press-release/?page=0','https://www.trai.gov.in/notifications/press-release','https://www.trai.gov.in/']),
 ('DoPT','Government notices','dopt',['https://dopt.gov.in/archives?page=orders-and-notices','https://doptcirculars.nic.in/HindiCircular.aspx?Circular=O','https://doptcirculars.nic.in/HindiCircular.aspx?Circular=N','https://documents.doptcirculars.nic.in/D2/D02est/Punctualityinstructionsdated15062024Yt59z.pdf']),
 ('Supreme Court of India','Courts','court',['https://www.sci.gov.in/latest-orders/','https://www.sci.gov.in/notices-and-circulars/','https://www.sci.gov.in/']),
 *[('UIDAI',cat,'uid',['https://uidai.gov.in/en/'+path]) for cat,path in [('Official Memorandum','official-memorandums'),('Circular','circulars'),('Gazette','gazetted-notifications'),('Authentication','authentication-documents'),('Enrolment & Update','enrolment-documents'),('Press release','press-releases')]]]
def date(s):
    try:
        m=re.search(r'\b(\d{1,2})[./-](\d{1,2})[./-](20\d\d)\b',s)
        if m:return dt.date(*map(int,m.groups()[::-1])).isoformat()
        return parsedate_to_datetime(s).astimezone(IST).date().isoformat()
    except Exception:return ''
def listing(kind,url,raw):
    items=[];seen=0;mode='listing'
    def add(t,l,d=''):
        nonlocal seen
        t=norm(t)
        if not l or not permitted(l) or not title_ok(t) or sensitive(t):return
        seen+=1
        if relevant(t) or kind=='uid':
            items.append((t,l,d))
    if raw=='PDF':
        # Verify the PDF signature only, never imply a fresh list from a static PDF.
        return 'reference',1,[]
    if kind in ('law','parl') and raw.strip().startswith('{'):
        objs=json.loads(raw)['_embedded']['searchResult']['_embedded']['objects']
        for o in objs:
            item=o.get('_embedded',{}).get('indexableObject',{})
            uid=item.get('uuid','')
            if not re.fullmatch('[a-f0-9-]{36}',uid) or (kind=='law' and not relevant(item.get('name',''))):continue
            title=item.get('name','')
            issued=item.get('metadata',{}).get('dc.date.issued',[{}])[0].get('value','')[:10]
            add(title,('https://indiacode.gov.in/items/' if kind=='law' else 'https://elibrary.sansad.in/items/')+uid,issued if re.fullmatch(r'\d{4}-\d\d-\d\d',issued) else '')
    elif kind=='pib' and re.search(r'<(?:rss|feed)\b',raw,re.I):
        if '<!ENTITY' in raw:raise Skip('invalid feed')
        for row in ET.fromstring(raw).iter():
            if row.tag.split('}')[-1] not in ('item','entry'):continue
            fields={i.tag.split('}')[-1]:(i.text or i.get('href') or '') for i in row}
            l=resolve(url,fields.get('link') or fields.get('guid',''))
            if l and re.search(r'\bPRID=\d+',l,re.I):add(fields.get('title',''),l,date(fields.get('pubDate','')))
    else:
        p=Page(raw);body=' '.join(p.words)
        if kind=='uid':
            for i,line in enumerate(p.words):
                if 'press-releases' in url and date(line):
                    for caption in p.words[max(i-7,0):i][::-1]:
                        caption=re.sub(r'\s*\|?\s*English$','',caption,flags=re.I)
                        if len(caption)>24 and not re.search('language document|explore official|press releases|download|file size',caption,re.I):
                            add(caption,url,date(line));break
                if 'uploaded on' not in line.lower():continue
                d=date(' '.join(p.words[i:i+3]))
                for t in p.words[max(i-13,0):i+1][::-1]:
                    t=re.split(r'Doc Type|Uploaded On',t,flags=re.I)[0].strip()
                    if len(t)>16 and not re.search(r'^(?:official memorandums?|gazetted notifications?|authentication documents?|enrolment documents?|circulars?|download|size|other language|document type|view document|file type|[0-9].*language document)$|\b(?:mb|kb|size|pdf)\b',t,re.I):
                        if d:add(t,url,d)
                        break
        for t,u,row in p.links:
            if kind=='dopt' and 'HindiCircular.aspx' in url:
                l=resolve(url,u.strip().replace(' ','%20'))
                if not l or not l.lower().endswith('.pdf'):continue
                m=re.search(r'\b(\d\d/\d\d/20\d\d)\s+(.+)',row)
                if m and date(m[1]):
                    caption=m[2].removesuffix(t).strip()
                    if len(caption)>4:add(caption,l,date(m[1]))
                continue
            l=resolve(url,u)
            if not l:continue
            if kind=='pib' and re.search(r'\bPRID=\d+',l,re.I):add(t,l)
            if kind=='parl' and re.search('/(?:items|handle)/',l) and relevant(t):add(t,l)
            if kind=='law' and re.search(r'/handle/|/bitstream/|\.pdf',l,re.I) and re.search(r'act|rule|regulation|aadhaar',t,re.I):add(t,l)
            if kind=='uid' and re.search(r'\.pdf\b|pdf-preview',l,re.I) and len(t)>18 and not re.search('download|file size|view document',t,re.I):add(t,l)
            if kind in ('trai','court','dopt','police') and re.search(r'\.pdf\b|/view-pdf/|/gazettefile/|/press-release/|/whats-new/|/orders-and-notices/',l,re.I):
                if len(t)<15 or re.match(r'view|download',t,re.I):t=row
                if kind!='police' or re.search(r'gazette|राजपत्र',t,re.I):add(t,l)
        if kind=='police':
            issues=re.findall(r'delhi police gazette\s+\w+\s+20\d\d',body,re.I)
            if issues:seen=max(seen,len(issues))
        if kind=='law' and relevant(body) and re.search(r'Act ID|Section 1\.|201618|Enactment Date',body,re.I):
            seen=max(seen,1)
            for t in p.words:
                if len(t)>25 and relevant(t) and re.search('regulations|rules|amendment',t,re.I):add(t,url)
        if kind=='parl' and '/items/' in url and relevant(body) and 'dc.' in body:
            mode='reference';seen=max(1,seen)
        if kind=='dopt' and re.search(r'Orders and Notices',body,re.I) and re.search(r'Published Date\s*:?\s*\d{1,2}[./-]\d{1,2}[./-]20\d\d',body,re.I):
            seen=max(seen,len(re.findall(r'Published Date\s*:?\s*\d{1,2}[./-]\d{1,2}[./-]20\d\d',body,re.I)))
            for t in p.words:
                if relevant(t):add(t,url)
        if kind=='pib' and re.search('Displaying 0 Press Releases',body,re.I) and 'Press Information Bureau' in body:return 'listing',0,[]
    if not seen:
        if not raw.strip():raise Skip('empty response')
        if '__NEXT_DATA__' in raw or '<app-root' in raw or 'id="root"' in raw:raise Skip('requires JavaScript')
        raise Skip('no readable entries')
    return mode,seen,list(dict.fromkeys(items))[:100]
# Alternate collections never imply successful access to the primary publisher.
FALLBACK={
 'law':('UIDAI · Acts','https://uidai.gov.in/en/acts'),
 'court':('UIDAI · Judgements','https://uidai.gov.in/en/judgements'),
 'pib':('UIDAI · Press releases','https://uidai.gov.in/en/press-releases')}
def dopt_render(url):
    # Only the public DoPT archive, after an allowed 200 response from load().
    # Use a blank temporary Chrome profile, its standard sandbox, no Actions
    # credentials, no existing browser profile and no general URL input.
    if url!='https://dopt.gov.in/archives?page=orders-and-notices' or os.getenv('RUNNER_OS')!='Linux':
        raise Skip('requires JavaScript')
    import subprocess,tempfile,shutil
    chrome=shutil.which('google-chrome')
    if not chrome:raise Skip('requires JavaScript')
    with tempfile.TemporaryDirectory() as tmp:
        cmd=[chrome,'--headless','--no-first-run','--disable-background-networking',
             '--disable-extensions','--user-data-dir='+tmp+'/profile',
             '--virtual-time-budget=15000','--dump-dom',url]
        try:
            res=subprocess.run(cmd,cwd=tmp,env={'HOME':tmp,'PATH':'/usr/local/bin:/usr/bin:/bin','LANG':'C.UTF-8'},
                              stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,timeout=43,check=True)
        except subprocess.SubprocessError:raise Skip('render unavailable')
        if len(res.stdout)>5000000:raise Skip('size limit')
        doc=res.stdout.decode('utf8','replace')
        if not re.search('Orders and Notices',doc,re.I) or re.search(r'<title[^>]*>[^<]*(?:captcha|blocked|forbidden|denied|error)',doc,re.I):raise Skip('no readable entries')
        return doc

def check_feed(f):
    org,cat,kind,urls=f;attempts=[];best=None;other=[]
    for u in urls:
        if best and kind=='dopt' and 'HindiCircular.aspx' not in u:break
        try:
            dest,raw=load(u,True)
            try:
                mode,count,rows=listing(kind,dest,raw)
            except Skip as problem:
                if kind!='dopt' or str(problem)!='requires JavaScript' or dest!=urls[0]:raise
                mode,count,rows=listing(kind,dest,dopt_render(dest))
            attempts.append({'url':u,'status':mode})
            if mode=='reference':
                if not best:best=(dest,mode,count,rows)
                continue
            if best and kind=='dopt' and 'HindiCircular.aspx' in u:
                other.append((dest,count,rows))
            else:best=(dest,mode,count,rows)
            if kind=='dopt' and 'Circular=O' in u:continue
            if kind!='pib' or rows:break
        except Exception as ex:
            attempts.append({'url':u,'status':reason(ex)})
            if reason(ex) in ('robots exclusion','HTTP 429','access restricted','HTTP 403') and kind!='dopt':break
    dest,mode,count,rows=best or (urls[0],'unavailable',0,[])
    for extra,n,matches in other:
        count+=n; rows+=matches
    log=dict(name=org+' · '+cat,url=dest,mode=mode,seen=count,matches=len(rows),attempts=attempts,error='' if best else attempts[-1]['status'])
    if kind=='dopt' and 'HindiCircular.aspx' in dest:
        log['scope']='DoPT CCIS · Hindi listings'
        log['notificationURLs']=[l for _,l,_ in (other[0][2] if other else [])]
    if mode!='listing' and kind in FALLBACK:
        label,u=FALLBACK[kind]
        try:
            end,body=load(u,True)
            state,n,entries=listing('uid',end,body)
            if state!='listing' or not entries:raise Skip('no readable entries')
            log['alternate']={'name':label,'url':end,'seen':len(entries),'titles':[t for t,_,d in entries[:10]]}
            attempts.append({'url':u,'status':'alternate only'})
        except Exception as ex:attempts.append({'url':u,'status':reason(ex)})
    return log,rows

def key(r):
    u=urlsplit(r['url'])
    h=root(u.hostname)
    if h=='pib.gov.in':
        for k,v in parse_qsl(u.query):
            if k.lower()=='prid':return 'PIB-'+v
    return h+u.path.rstrip('/')+'?'+u.query+('' if r.get('direct') or u.path.lower().endswith('.pdf') else ' '+norm(r['title']).casefold())
def matches(r):
    return r.get('authority')=='UIDAI' or relevant(r.get('title',''))
# Reviewed public evidence imported from the Library; extend this exact-record list on subsequent synchronisations.
# Exact immutable entries, not a broader crawler allowlist. Source coverage remains separate.
REVIEWED_LIBRARY_RECORDS=json.loads(r'''[{"id":"NEWS-20261227-1","title":"Delhi civil engineering posts on deputation","authority":"Irrigation and Flood Control Department, Government of NCT of Delhi","category":"Public notice","date":"2026-12-26","label":"Public listing","desc":"The 11 December letter asks for the notice to appear on 26 December. It invites eligible officers to apply for Executive Engineer (Civil) or Surveyor of Works (Civil) posts on deputation.","url":"https://delhi.gov.in/sites/default/files/notifications/document_28.pdf","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-2","title":"Thirty years of PESA and the role of Gram Sabhas","authority":"Press Information Bureau · Backgrounder","category":"Press release","date":"2026-12-26","label":"Posted","desc":"The backgrounder describes Gram Sabha responsibilities in Scheduled Areas and reports the launch of the PESA app on 24 December.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355440&lang=2&reg=48","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-3","title":"National awards presented to 22 children in 2026","authority":"Ministry of Women and Child Development · PIB","category":"Press release","date":"2026-12-26","label":"Posted","desc":"The ministry reports that 22 children from 16 states and union territories received the Pradhan Mantri Rashtriya Bal Puraskar on 26 December. Three awards were posthumous.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355472&lang=2&reg=48","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-4","title":"Chennai facility for testing valves and taps","authority":"Ministry of Consumer Affairs, Food and Public Distribution · PIB","category":"Press release","date":"2026-12-26","label":"Posted","desc":"National Test House opened the facility on 24 December. It tests sanitary tapware for leaks and hydraulic performance under IS 8931:2021.","url":"https://www.pib.gov.in/PressReleaseIframePage.aspx?PRID=2355438&lang=2&reg=48","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-5","title":"NSFDC education loan disbursements for 2023–24 to 2025–26","authority":"Ministry of Social Justice and Empowerment · PIB","category":"Press release","date":"2026-12-26","label":"Posted","desc":"The ministry reports disbursements of ₹35.05 crore for 756 Scheduled Caste students over three financial years. The scheme covers professional and technical studies in India and abroad.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355497&lang=2&reg=48","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-6","title":"Petroleum and natural gas sector review for 2026","authority":"Ministry of Petroleum and Natural Gas · PIB","category":"Press release","date":"2026-12-26","label":"Posted","desc":"The review reports 32.64 crore active domestic LPG consumers, including 10.57 crore Ujjwala beneficiaries. It also covers gas distribution, refining and exploration.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355441&lang=1&reg=3","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-7","title":"Piped gas network reaches all 58 villages in Gandhinagar tehsil","authority":"Ministry of Home Affairs · PIB","category":"Press release","date":"2026-12-26","label":"Posted","desc":"The ministry identifies Ranasan as the last village connected in the tehsil. The coverage figure counts villages. The release does not give a connection rate for individual households.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2355531&lang=2&reg=48","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-8","title":"Coal mine rescue operations in East Jaintia Hills, Meghalaya","authority":"Ministry of Home Affairs · PIB Shillong","category":"Press release","date":"2026-12-26","label":"Posted","desc":"The NDRF used ropes and gas detectors in its search near Thangsko. The ministry reports that rescuers paused at about 5:30 pm on 26 December and planned to resume the following morning.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355572&reg=48&lang=2","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-9","title":"Digital public services and financial inclusion in India","authority":"Ministry of Personnel, Public Grievances and Pensions · PIB","category":"Press release","date":"2026-12-25","label":"Posted","desc":"The Chief Economic Adviser released a case study tracing digital governance projects from Gujarat to national programmes. The release summarises findings on service delivery and financial access.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355258&lang=1&reg=3","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-10","title":"Video hearing support by Supreme Court courtroom on 24 December","authority":"Supreme Court of India","category":"Courts","date":"2026-12-24","label":"Notice dated","desc":"The Court lists the court masters and moderators handling video hearings on 24 December 2026 and explains how participants could seek technical help that day.","url":"https://cdnbbsr.s3waas.gov.in/s3ec0490f1f4972d133619a60c30f3559e/uploads/2026/12/2026122415.pdf","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-11","title":"Mobile network quality assessment in Khordha district, Odisha","authority":"TRAI","category":"Press release","date":"2026-12-24","label":"Listed by TRAI","desc":"TRAI identifies its district assessment as press release 176 of 2026. The official page links the report. Individual test results could not be checked because the PDF was unavailable.","url":"https://www.trai.gov.in/notifications/press-release/trai-assesses-mobile-network-quality-across-khordha-district-odisha","direct":false,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-12","title":"Highway land acquisition schedule for Solapur district, Maharashtra","authority":"Ministry of Road Transport and Highways · Gazette of India","category":"Gazette","date":"2026-12-24","label":"Gazette issue dated","desc":"S.O. 6957(E) identifies parcels for the Ahmednagar–Solapur–Akkalkot corridor. The notification ties vesting to Gazette publication. The issue bears 24 December and its electronic identifier carries 25 December.","url":"https://egazette.gov.in/WriteReadData/2026/279076.pdf","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-13","title":"Employment incentive payments under PM Viksit Bharat Rozgar Yojana","authority":"Ministry of Labour and Employment · Rajya Sabha","category":"Parliament","date":"2026-12-24","label":"Answer dated","desc":"Answer 588 reports payments of ₹1,120.64 crore to 19.84 lakh first-time employees under Part A. The annexure breaks down beneficiaries by state and gender.","url":"https://sansad.in/getFile/annex/272/AU588_shnU02.pdf?source=pqars","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-14","title":"Civil aviation rules and preparations for implementation","authority":"Ministry of Civil Aviation · Lok Sabha","category":"Parliament","date":"2026-12-24","label":"Answer dated","desc":"Answer 701 describes the 220 rules in the Bharatiya Vayuyan Niyam, 2026 and identifies 1 January 2027 as the commencement date. It covers licensing, airworthiness and aviation safety.","url":"https://sansad.in/getFile/lsapps/loksabhaquestions/annex/189/AU701_c391JC.pdf?source=lsapps","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-15","title":"Integrated GST amendment bill on interstate services and online platforms","authority":"Lok Sabha","category":"Parliament","date":"2026-12-24","label":"Passed by Lok Sabha","desc":"Bill 164-C proposes changes to the definition of exported services and taxation through electronic commerce operators. It proposes a general start of 1 January 2027 and 1 April for clause 3.","url":"https://sansad.in/getFile/BillsTexts/LSBillTexts/PassedLoksabha/aspassed1224202645748PM.pdf?source=legislation","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261227-16","title":"Central GST amendment bill on services supplied through online platforms","authority":"Lok Sabha","category":"Parliament","date":"2026-12-24","label":"Passed by Lok Sabha","desc":"Bill 163-C proposes changes to section 9 on tax liability for specified services arranged through electronic commerce operators. The bill proposes 1 April 2027 as the general start date, subject to exceptions.","url":"https://sansad.in/getFile/BillsTexts/LSBillTexts/PassedLoksabha/as%20passed%20ls1224202645726PM.pdf?source=legislation","direct":true,"first":"2026-12-27","last":"2026-12-27","library_import":true},{"id":"NEWS-20261226-1","title":"Telecom subscriptions and broadband statistics for November 2026","authority":"TRAI","category":"Reports","date":"2026-12-24","label":"Published","desc":"Press release 174/2026 links to the report series. The figures refer to November.","url":"https://www.trai.gov.in/sites/default/files/2026-12/PR_No.174of2026.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-3","title":"Commerce ministry review of exports and trade agreements","authority":"PIB","category":"Press release","date":"2026-12-23","label":"Published","desc":"Year-end review covering export performance, trade talks and access to overseas markets.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2353688&lang=2&reg=48","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-4","title":"Telecom tariffs for domestic leased circuits • Press release 173/2026","authority":"TRAI","category":"Press release","date":"2026-12-22","label":"Published","desc":"Read with the 73rd amendment order for the regulatory text on leased circuits.","url":"https://www.trai.gov.in/sites/default/files/2026-12/PR_No173of2026.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-5","title":"Delhi Laws (Special Provisions) Second (Amendment) Bill, 2026 — introduced text","authority":"Gazette of India","category":"Gazette","date":"2026-12-21","label":"Bill published in Gazette","desc":"The 21 December Gazette records introduction of the bill proposing an extension through 2030. The enacted text was separately published on 26 December as Act 25 of 2026 (279103).","url":"https://egazette.gov.in/WriteReadData/2026/278986.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-6","title":"Delhi public holiday notification for Guru Tegh Bahadur’s martyrdom day","authority":"Delhi Gazette","category":"Gazette","date":"2026-12-14","label":"Holiday","desc":"This is the holiday date. Read the issue for the notification date and the institutions covered.","url":"https://egazette.gov.in/WriteReadData/2026/278723.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-7","title":"Commencement notification for the Constitution (107th Amendment) Act","authority":"Gazette of India","category":"Gazette","date":"2026-12-12","label":"Effective","desc":"S.O. 6787(E) identifies the commencement date. Read the amendment separately.","url":"https://egazette.gov.in/WriteReadData/2026/278700.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-8","title":"Advance calendar for statistical releases, 2026–27","authority":"MoSPI","category":"Public data","date":"2026","label":"Edition","desc":"Check the November revision for release dates and links to published data.","url":"https://www.mospi.gov.in/uploads/documents/releaseCalender/1796812454321-ARC%202026-27%20updated%20till%20November%202026.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-11","title":"CPGRAMS annual report for 2026 released on Good Governance Day","authority":"Ministry of Personnel, Public Grievances and Pensions · PIB","category":"Press release","date":"2026-12-25","label":"Posted","desc":"The ministry announced the release of the public grievance report and the assessment of Special Swachhata Campaign 6. This link opens the announcement.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355311&lang=1&reg=48","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-12","title":"Banking corporate governance reforms proposed in Bill 167 of 2026","authority":"Lok Sabha · Gazette of India","category":"Gazette","date":"2026-12-24","label":"Gazette date","desc":"The bill introduced on 24 December proposes changes to the State Bank of India Act and the bank nationalisation laws of 1970 and 1980. This issue records introduction only.","url":"https://egazette.gov.in/WriteReadData/2026/279075.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-13","title":"E-passport rollout and pending applications across India","authority":"Ministry of External Affairs · Rajya Sabha","category":"Parliament","date":"2026-12-24","label":"Answer dated","desc":"Reply to unstarred question 574 gives e-passport totals through 30 November 2026 and lists pending applications by regional office as of 14 December.","url":"https://sansad.in/getFile/annex/272/AU574_zOKkva.pdf?source=pqars","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-14","title":"Airline compensation for involuntary travel class downgrades","authority":"Ministry of Civil Aviation · Lok Sabha","category":"Parliament","date":"2026-12-24","label":"Answer dated","desc":"Reply to unstarred question 769 explains how compensation varies between domestic and international flights and outlines ticket refund timelines.","url":"https://sansad.in/getFile/lsapps/loksabhaquestions/annex/189/AU769_ZhQqWM.pdf?source=lsapps","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-15","title":"Mobile network drive tests in Tirupati and nearby areas","authority":"TRAI","category":"Press release","date":"2026-12-24","label":"Release dated","desc":"Release 175/2026 reports on 360 km of routes and eight hotspots tested on 24–26 October 2026. The measurements cover Tirupati and surrounding areas.","url":"https://www.trai.gov.in/sites/default/files/2026-12/PR_No175of2026.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-16","title":"Additional rural employment days in drought-affected areas of five states","authority":"Ministry of Rural Development · PIB","category":"Press release","date":"2026-12-24","label":"Posted","desc":"The ministry reported approval of 50 extra days for 2026–27 in notified areas of Andhra Pradesh, Karnataka, Maharashtra, Rajasthan and Telangana, bringing the guarantee to 175 days.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2354713&lang=1&reg=1","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-17","title":"Scheduled Tribes and national averages for education and health","authority":"Ministry of Tribal Affairs · PIB","category":"Press release","date":"2026-12-24","label":"Posted","desc":"A Lok Sabha reply compares literacy, enrolment, child mortality and anaemia. The tables identify the survey periods for each indicator.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2354745&lang=1&reg=3","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-18","title":"Delhi civil services volleyball practice camp and final trials","authority":"General Administration Department, Government of NCT of Delhi","category":"Order","date":"2026-12-24","label":"Order dated","desc":"The order schedules practice in Pitampura on 26–27 December 2026 for shortlisted players and final selection trials on 2 January 2027.","url":"https://gad.delhi.gov.in/sites/default/files/gad/circulars-orders/practice_camp_for_aics_volleyball_team.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261226-20","title":"Temporary vehicle gate closures at the Supreme Court","authority":"Supreme Court of India","category":"Courts","date":"2026-12-23","label":"Circular dated","desc":"Circular 1/17/2026/SCA(AS) lists maintenance dates and alternative vehicle entrances. Closures vary by gate between 24 December 2026 and 3 January 2027.","url":"https://cdnbbsr.s3waas.gov.in/s3ec0490f1f4972d133619a60c30f3559e/uploads/2026/12/2026122316.pdf","direct":true,"first":"2026-12-26","last":"2026-12-26","library_import":true},{"id":"NEWS-20261228-1","title":"Aadhaar-linked disbursement of post-matric scholarships for Scheduled Caste students","authority":"Ministry of Social Justice and Empowerment / PIB","category":"DBT / Section 7","date":"2026-12-24","label":"PIB publication","desc":"The ministry reported 4,753,420 beneficiaries in FY 2025–26 and explained that the central scholarship share is transferred to Aadhaar-seeded bank accounts under DBT. The release summarises a written Lok Sabha reply, not a new rule.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2354767&lang=1&reg=3","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-2","title":"Consultation paper on online safety and platform accountability","authority":"Ministry of Electronics and Information Technology / PIB","category":"Policy","date":"2026-12-24","label":"Consultation release","desc":"MeitY released proposals for platform accountability, removal of serious unlawful content and decentralised grievance redress. Public comments are invited until 31 January 2027; the proposals are not enacted requirements.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2354876&lang=2&reg=48","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-3","title":"Digital-arrest and cyber-fraud public advisory","authority":"Ministry of Electronics and Information Technology / PIB","category":"Public notice","date":"2026-12-27","label":"PIB publication","desc":"The ministry warns against fraudsters impersonating government agencies, explains the use of manipulated content in scams, and advises reporting fraud through 1930. This warning discusses the 24 December online-safety consultation.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355644&lang=2&reg=48","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-4","title":"Appropriation (No. 4) Act, 2026 — presidential assent and publication","authority":"Ministry of Law and Justice / Legislative Department","category":"Gazette","date":"2026-12-26","label":"Gazette publication and assent","desc":"Act 24 of 2026 authorises supplementary expenditure of Rs 157,702.19 crore from the Consolidated Fund for FY 2026–27, allocated by its Schedule. Verified from the indexed official Gazette PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279102.pdf#page=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-5","title":"Delhi Laws (Special Provisions) Second (Amendment) Act, 2026 — enacted text","authority":"Ministry of Law and Justice / Legislative Department","category":"Gazette","date":"2026-12-26","label":"Gazette publication and assent","desc":"Act 25 of 2026 received assent on 26 December and replaces 2026 with 2030 in the principal Act’s duration provision. This is the enacted text, distinct from the 21 December bill (278986). Verified in the indexed official PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279103.pdf#page=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-6","title":"Commencement of the Sustainable Harnessing and Advancement of Nuclear Energy for Transforming India Act, 2025","authority":"Department of Atomic Energy","category":"Gazette","date":"2026-12-24","label":"Gazette publication and commencement","desc":"S.O. 6935(E), published on 24 December 2026, fixes that same date for commencement of the provisions of Act 39 of 2025 under section 1(2). Verified from the indexed official Gazette PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279053.pdf#page=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-7","title":"Legal metrology reforms and Indian Standard Time rules: 2026 review","authority":"Department of Consumer Affairs / PIB","category":"Reports","date":"2026-12-27","label":"PIB publication","desc":"The review describes the 27 August notification of the Indian Standard Time Rules, the White Rabbit time-distribution network and three consolidated regulatory e-books released on 24 December. The review itself does not establish a new commencement date.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355636&lang=1&reg=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-8","title":"Sixth National Conference of Chief Secretaries: 26–27 December 2026","authority":"Prime Minister’s Office / PIB","category":"Governance","date":"2026-12-27","label":"PIB publication","desc":"The official report describes the conference’s discussions on drug prevention, district-level export strategies, tourism and service delivery. These are conference directions and priorities, not statutory amendments.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PMO=3&PRID=2355742&lang=1&reg=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-9","title":"ICAR and DARE agricultural research: 2026 year-end review","authority":"Ministry of Agriculture and Farmers Welfare / PIB","category":"Reports","date":"2026-12-27","label":"PIB publication","desc":"The ministry’s annual summary reports 386 crop varieties, contingency plans covering 651 agricultural districts and carbon-credit payments initiated for farmers in Punjab and Haryana. These are ministry-reported achievements.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355616&lang=1&reg=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261228-10","title":"Mining policy and mineral-sector developments: 2026 year-end review","authority":"Ministry of Mines / PIB","category":"Reports","date":"2026-12-27","label":"PIB publication","desc":"The ministry reviews mineral block auctions, the Unified Mining Portal, critical-mineral exploration and reforms described during 2026. Consult individual statutes and notifications for their legal text and effective dates.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2355634&lang=1&reg=1","direct":true,"first":"2026-12-28","last":"2026-12-28","library_import":true},{"id":"NEWS-20261229-1","title":"Aadhaar App downloads and resident update services","authority":"UIDAI / Ministry of Electronics and IT / PIB","category":"Aadhaar services","date":"2026-12-28","label":"PIB publication","desc":"UIDAI reported 10.15 crore app downloads, 1.61 crore free email updates, 1.08 crore mobile updates and 27.6 lakh address updates. Mobile updates require access to the existing linked mobile number. These are reported service figures, not a regulation.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356039","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-2","title":"Maharashtra–India Post memorandum on DIGIPIN adoption","authority":"Department of Posts / Ministry of Communications / PIB","category":"Governance","date":"2026-12-28","label":"PIB publication (MoU signed 24 December)","desc":"The 24 December memorandum promotes a geo-coded addressing framework for public services, beneficiary onboarding and grievance redress. DIGIPIN complements postal addresses and is distinct from Aadhaar.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2355949","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-3","title":"Government measures against fraudulent digital lending applications","authority":"Ministry of Finance / PIB","category":"Public notice","date":"2026-12-28","label":"PIB publication","desc":"The ministry describes RBI’s public digital lending application directory, operational since 1 July 2025, with 3,207 entries on 22 December 2026. It reports 674 fraudulent apps blocked by 30 November and summarises existing regulatory safeguards.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356125","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-4","title":"NIDHI+ digital hospitality registry and regulatory-burden review","authority":"Ministry of Tourism / PIB","category":"Governance","date":"2026-12-28","label":"Lok Sabha reply published by PIB","desc":"The minister reports that NIDHI+ covers accommodation and other tourism businesses. The reply states voluntary hotel project approval was discontinued with effect from 26 May 2026 and includes state-wise registration data.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2355851","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-5","title":"Good Governance Week 2026: district public-service and grievance campaign","authority":"Department of Administrative Reforms and Public Grievances / PIB","category":"Governance","date":"2026-12-28","label":"PIB publication (campaign 18–25 December)","desc":"The department reports the nationwide campaign across all 36 states and Union territories, including service-delivery camps and grievance redress. It records 839 documented good governance practices; the release contains differing summary and body totals for some other metrics.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356107","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-6","title":"Operational metro network and Chennai project status","authority":"Ministry of Housing and Urban Affairs / PIB","category":"Reports","date":"2026-12-28","label":"PIB publication","desc":"The ministry reported 1,216 km of operational metro network across 26 cities and outlined Chennai Metro funding and proposed extensions. The annexure provides city and state-level operational lengths, distinguishing approved projects from proposals.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2355883","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-7","title":"Trade Marks (Amendment) Bill, 2026: proposed digital registration reforms","authority":"Ministry of Commerce and Industry / PIB","category":"Policy","date":"2026-12-28","label":"PIB bill introduction report","desc":"The ministry reports introduction in Rajya Sabha of proposals including shorter opposition periods, electronic procedures and recognition of digital and sensory marks. These are proposed amendments, not enacted law.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356087","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-8","title":"Designs (Amendment) Bill, 2026: proposed digital design protection","authority":"Ministry of Commerce and Industry / PIB","category":"Policy","date":"2026-12-28","label":"PIB bill introduction report","desc":"The release describes proposed protection of digital designs including interfaces and animations, a multi-design application procedure and international filing arrangements. It reports a bill, not a change already in force.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356077","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-9","title":"Geographical Indications (Amendment) Bill, 2026: proposed producer protections","authority":"Ministry of Commerce and Industry / PIB","category":"Policy","date":"2026-12-28","label":"PIB bill introduction report","desc":"The ministry reports introduction in Rajya Sabha of proposed changes to GI registration, producer rights, protection from misuse and international recognition. No commencement or enacted status is established by the release.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356088","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-10","title":"Eighth Central Pay Commission terms and NPS pension grievances","authority":"Ministry of Finance / Department of Expenditure / Lok Sabha","category":"Parliament","date":"2026-12-28","label":"Lok Sabha written answer No. 924","desc":"The answer states pension is among the commission’s terms of reference, reports 46,306 resolved NPS grievances through 30 November 2026, and outlines the existing grievance escalation timelines. Verified in the indexed official answer PDF.","url":"https://sansad.in/getFile/lsapps/loksabhaquestions/annex/189/AU924_TANB3g.pdf?source=lsapps","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-11","title":"Rajasthan six-month fiscal review for April–September 2026","authority":"Government of Rajasthan / Finance Department","category":"Reports","date":"2026-12-24","label":"Portal listing date (review undertaken 23 December)","desc":"The statutory review under section 9(2) of the state FRBM Act compares receipts, expenditure and sector performance against budget estimates. It identifies the figures as unaudited and subject to revision.","url":"https://finance.rajasthan.gov.in/PDFDOCS/FRBM/15316.pdf","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261229-12","title":"Rajasthan revised budget finalisation meeting notice for disaster management","authority":"Government of Rajasthan / Finance Department","category":"Governance","date":"2026-12-28","label":"Notice date","desc":"Notice F.2(26)FD/Exp.5/2026 reschedules the Disaster Management and Relief Department’s budget finalisation committee meeting to 6 January 2027, retaining the earlier venue and instructions.","url":"https://finance.rajasthan.gov.in/PDFDOCS/OTHERS/15317.pdf","direct":true,"first":"2026-12-29","last":"2026-12-29","library_import":true},{"id":"NEWS-20261230-1","title":"Aadhaar Enabled Payment System onboarding for cooperative banks","authority":"Ministry of Cooperation / PIB","category":"Aadhaar services","date":"2026-12-29","label":"PIB publication of Lok Sabha reply","desc":"The ministry describes UIDAI’s framework introduced on 1 August 2025: state cooperative banks onboard as authentication/e-KYC agencies, district central banks may use them as sub-agencies, and the national urban cooperative umbrella body is designated as an authentication agency. This reply reports an existing framework, not a new regulation.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356571","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-2","title":"Aadhaar-seeded fellowship payments for OBC research students","authority":"Ministry of Social Justice and Empowerment / PIB","category":"DBT / Section 7","date":"2026-12-29","label":"PIB publication (Rajya Sabha reply 23 December)","desc":"The ministry reports 2,506 fellowships in FY 2025–26 and about Rs 450.55 crore utilised over five financial years. Monthly fellowship assistance is disbursed through direct benefit transfer into eligible scholars’ Aadhaar-seeded bank accounts.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356553","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-3","title":"Census 2027: digital enumeration and remaining fieldwork schedule","authority":"Ministry of Home Affairs / PIB","category":"Governance","date":"2026-12-29","label":"PIB publication","desc":"The ministry reports the progress of the two census phases and schedules population enumeration for the remaining states and union territories from 25 January to 28 February 2027, with self-enumeration available 10–24 January. It describes mobile collection and online monitoring.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356437","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-4","title":"Ayushman Vay Vandana senior-citizen enrolment and coverage update","authority":"Ministry of Health and Family Welfare / PIB","category":"Governance","date":"2026-12-29","label":"PIB publication (figures to 30 November 2026)","desc":"The ministry reports 1.41 crore cards and 25.61 lakh authorised admissions for people aged 70 and over. It explains the additional shared annual top-up cover of up to Rs 5 lakh and wallet arrangements for existing AB-PMJAY families.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356412","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-5","title":"SVAMITVA property cards, rural credit and GIS planning","authority":"Ministry of Panchayati Raj / PIB","category":"Governance","date":"2026-12-29","label":"PIB publication (figures to 24 December)","desc":"The ministry reports 17,081 loans against SVAMITVA property cards worth Rs 2,250.12 crore and explains the use of drone survey maps and Gram Manchitra in village planning. These are reported scheme outcomes, not a new land-title law.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356508","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-6","title":"Geriatric caregiving services and district-wise SHATAYU dashboard","authority":"Ministry of Social Justice and Empowerment / PIB","category":"Governance","date":"2026-12-29","label":"PIB publication of Rajya Sabha reply","desc":"The ministry describes trained caregiver programmes, the district-wise SHATAYU dashboard, support for 764 senior citizen homes and grievance redress through Elderline 14567. The projections cited in the reply are estimates, not a census count.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356638","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-7","title":"Rajasthan primary agricultural credit societies as citizen service centres","authority":"Ministry of Cooperation / PIB","category":"Reports","date":"2026-12-29","label":"PIB publication","desc":"The ministry reports that 5,894 Rajasthan PACS function as Common Service Centres, with district figures for Chittorgarh, Pratapgarh and Udaipur; its annexure also covers medicine and agricultural service centres.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356574","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-8","title":"Atal Pension Yojana gross enrolment milestone","authority":"Ministry of Finance / PIB","category":"Reports","date":"2026-12-29","label":"PIB publication (milestone 16 December)","desc":"The ministry reports over 10 crore cumulative gross enrolments on 16 December and a female share of 55.35 percent in FY 2026–27 gross enrolments. Gross enrolments should not be equated with active subscriber counts.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356715","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-9","title":"Experimental Index of Services Production for October 2026","authority":"Ministry of Statistics and Programme Implementation / PIB","category":"Public data","date":"2026-12-29","label":"PIB publication (October reference period)","desc":"MoSPI publishes trial indices for 22 service subsectors using base year 2024–25. It reports overall year-on-year growth of 9.9 percent and notes that these monthly indices are experimental.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356447","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-10","title":"National Anti-Doping (Amendment) Bill, 2026: passage by Parliament","authority":"Ministry of Youth Affairs and Sports / PIB","category":"Parliament","date":"2026-12-29","label":"PIB report of parliamentary passage","desc":"The ministry reports both Houses passed the bill by 29 December. It describes proposed criminal liability for persons who enable doping while athletes’ self-administration remains subject to sporting sanctions. The release does not establish presidential assent or commencement.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2356667","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-11","title":"Educational rehabilitation for children with disabilities","authority":"Ministry of Social Justice and Empowerment / Lok Sabha","category":"Parliament","date":"2026-12-29","label":"Written answer No. 1203","desc":"The answer explains inclusive education provisions under the Rights of Persons with Disabilities Act, specialised institutes, assistive-device support under ADIP and Samagra Shiksha, and beneficiary data. It describes existing measures rather than new statutory rights.","url":"https://sansad.in/getFile/lsapps/loksabhaquestions/annex/189/AU1203_8NYkYq.pdf?source=lsapps","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-12","title":"Department of Posts Caretaker (Group C Post) Recruitment Rules, 2026","authority":"Ministry of Communications / Department of Posts","category":"Gazette","date":"2026-12-28","label":"Gazette publication and commencement (notification 22 December)","desc":"G.S.R. 1106(E) supersedes the 1992 recruitment rules subject to savings for earlier acts and specifies the post, pay level and deputation route. The rules commence on Gazette publication. Verified in the indexed official PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279113.pdf","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-13","title":"Declaration of intent to acquire pipeline land-use rights in Uttar Pradesh","authority":"Ministry of Petroleum and Natural Gas","category":"Gazette","date":"2026-12-28","label":"Gazette issue date (notice 24 December; electronic identifier 29 December)","desc":"S.O. 6967(E) declares intent under section 3(1) of the 1962 pipeline land-use rights law and gives interested persons 21 days from public availability to object. It does not itself establish completed acquisition. Verified in the indexed official PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279134.pdf","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"id":"NEWS-20261230-14","title":"ICSI Council and Regional Council online election results, 2026","authority":"Institute of Company Secretaries of India","category":"Gazette","date":"2026-12-28","label":"Gazette issue and notification date (electronic identifier 29 December)","desc":"The notification records online elections held on 17–18 December and counting on 26 December, declaring the elected members of the 15th Council and four Regional Councils. Verified in the indexed official Gazette PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279141.pdf","direct":true,"first":"2026-12-30","last":"2026-12-30","library_import":true},{"title":"India Post Aadhaar enrolment and update network: 2026 review","authority":"Department of Posts / PIB","category":"Services","date":"2026-12-30","label":"PIB year-end review, 30 December","desc":"The department reports providing enrolment and update services through 13,352 Aadhaar centres, including mobile facilities for remote areas. The review also records expansion of citizen-facing postal services.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357346","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-1","library_import":true},{"title":"Voluntary APAAR enrolment and protection of learner data","authority":"Ministry of Education / Rajya Sabha / PIB","category":"Parliament","date":"2026-12-30","label":"Written answer No. 980; PIB publication","desc":"The ministry reports over 23 crore academic IDs by December 2026 and states enrolment is voluntary and consent-based, with parental or guardian consent for school students. Annexures include state-wise IDs and opt-outs; the answer describes policy, not a new law.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357224","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-2","library_import":true},{"title":"Maharashtra Census 2027 population enumeration: optional Aadhaar question","authority":"Ministry of Home Affairs / PIB","category":"Services","date":"2026-12-30","label":"PIB publication; fieldwork dates in 2027","desc":"The state-specific briefing specifies online self-enumeration on 10–24 January and household visits on 25 January–28 February 2027. The notified questionnaire includes Aadhaar number if available; the release does not describe Aadhaar as mandatory.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357155","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-3","library_import":true},{"title":"Telecommunications reforms and citizen-facing fraud controls: 2026 review","authority":"Department of Telecommunications / PIB","category":"Telecom","date":"2026-12-30","label":"PIB year-end review","desc":"The department reviews telecom infrastructure and subscriber trends, Sanchar Saathi services, identification of fraudulent connections, the Financial Fraud Risk Indicator and IMEI verification. These are reported outcomes and services, not fresh statutory requirements.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357372","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-4","library_import":true},{"title":"Official advisory on fraudulent e-challan messages and payment links","authority":"Ministry of Road Transport and Highways / PIB","category":"Advisory","date":"2026-12-30","label":"PIB public advisory","desc":"The ministry warns about forged challan messages, imitation payment sites and malicious APKs. It advises verification and payment only through official e-challan portals and avoidance of sharing personal or banking details and OTPs.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357160","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-5","library_import":true},{"title":"Winter Session 2026: parliamentary business and seven bills passed by both Houses","authority":"Ministry of Parliamentary Affairs / PIB","category":"Parliament","date":"2026-12-30","label":"PIB session summary","desc":"Both Houses adjourned sine die on 30 December after seven sittings. The ministry reports seven bills passed by both Houses and summarises legislative business; passage alone does not establish assent or commencement.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357125","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-6","library_import":true},{"title":"Law Commission Report No. 290 on sentencing policy in India","authority":"Law Commission of India / PIB","category":"Report","date":"2026-12-30","label":"PIB publication and submission date; report dated 29 December","desc":"The Commission submitted its report on 30 December, recommending a structured sentencing framework grounded in existing law and a statutory National Sentencing Council. These are recommendations, not enacted changes.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357275","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-7","library_import":true},{"title":"Change to membership of Grievance Appellate Committee No. 1","authority":"Ministry of Electronics and Information Technology","category":"Gazette","date":"2026-12-22","label":"Gazette issue 22 December; notification 21 December; electronic identifier 28 December","desc":"S.O. 6919(E) amends the 2023 committee notification under rule 3A of the IT Rules 2021. The full-time member’s term runs from assumption of office until 7 February 2029 or earlier further orders. Verified in the indexed official PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279107.pdf","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-8","library_import":true},{"title":"Rajasthan industrial land direct allotment policy extension","authority":"Rajasthan State Industrial Development and Investment Corporation","category":"State Order","date":"2026-12-30","label":"Office order dated 30 December; validity through 31 March 2027","desc":"The corporation extends the validity of its Direct Allotment Policy 2025, previously valid through 31 December 2026, to 31 March 2027 under authority delegated by its board.","url":"https://riico.rajasthan.gov.in/writereaddata/Orders/202612300552265996323OD.pdf","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-9","library_import":true},{"title":"Delhi Subordinate Services Selection Board recruitment advertisement 07/2026","authority":"DSSSB / Government of NCT of Delhi","category":"State Notice","date":"2026-12-30","label":"Advertisement dated 30 December; application dates in 2027","desc":"The notice invites applications for specified posts in Delhi government departments and local bodies. The submission window runs from noon on 7 January to 11:59 pm on 5 February 2027. The official advertisement sets post-specific eligibility.","url":"https://dsssb.delhi.gov.in/sites/default/files/DSSSB/circulars-orders/final_advertisement_07-2026_1.pdf","direct":true,"first":"2026-12-31","last":"2026-12-31","id":"NEWS-20261231-10","library_import":true},{"title":"UIDAI OM: extension of Aadhaar app email-address update fee waiver through 2027","authority":"UIDAI","category":"Official Memorandum","date":"2026-12-30","label":"OM dated 30 December; uploaded 31 December; waiver 1 January–31 December 2027","desc":"The Enrolment and Update-I Division extends the previous ₹75 fee waiver for email-address updates made through the Aadhaar mobile app only, from 1 January through 31 December 2027. The office memorandum is signed with competent-authority approval; PIB independently announced the extension on 31 December.","url":"https://backend.uidai.gov.in/get/files/media/document/2026-12/OM-extension-of-email-update-waiver.pdf","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-1","library_import":true},{"title":"UIDAI opens Aadhaar Seva Kendra in Bhuj, Kachchh, Gujarat","authority":"UIDAI Regional Office Mumbai / PIB","category":"Services","date":"2026-12-31","label":"Inauguration and PIB publication, 31 December","desc":"UIDAI opened the Kachchh centre at JV Square-2, Mangalam, Sanskar Nagar, Bhuj. The release reports seven-day operation, enrolment and update services, accessible facilities, appointments and on-site grievance support.","url":"https://www.pib.gov.in/PressReleasePage.aspx?PRID=2357560&lang=2&reg=48","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-2","library_import":true},{"title":"Digital public infrastructure: Aadhaar generation, payments and service-delivery figures","authority":"Ministry of Electronics and Information Technology / Lok Sabha","category":"Parliament","date":"2026-12-30","label":"Written answer No. 1521; PIB republication 31 December","desc":"The ministry reports over 145 crore Aadhaar numbers generated, including over 2.40 crore in the preceding year; it also provides figures for UPI, DigiLocker, UMANG, API Setu and Aadhaar-linked DBT. This is a status report, not a new authentication rule.","url":"https://sansad.in/getFile/lsapps/loksabhaquestions/annex/189/AU1521_yWHimP.pdf?source=lsapps","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-3","library_import":true},{"title":"Public distribution system Aadhaar seeding and biometric transactions: 2026 review","authority":"Department of Food and Public Distribution / PIB","category":"Report","date":"2026-12-31","label":"PIB year-end review","desc":"The department reports about 78.6 crore PMGKAY beneficiaries, Aadhaar seeding for more than 99.8% of ration cards with at least one member linked, and over 98% of foodgrain transactions recorded through biometric or Aadhaar authentication. These are reported coverage figures, not a new eligibility rule.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357712","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-4","library_import":true},{"title":"Ten years of PM Matru Vandana Yojana: Aadhaar-linked maternity benefits","authority":"PIB / Government of India","category":"Services","date":"2026-12-31","label":"PIB feature; statistics as of 15 December 2026","desc":"The feature explains eligible maternity benefits paid to an Aadhaar-linked bank or post office account, including ₹5,000 for a first child and ₹6,000 for a second child if a girl. It reports Aadhaar facial authentication for new applicants since 21 May 2025 and 4.76 crore beneficiaries as of 15 December 2026.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2357602","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-5","library_import":true},{"title":"TRAI independent mobile network drive test across Charkhi Dadri and Bhiwani, Haryana","authority":"Telecom Regulatory Authority of India","category":"Telecom","date":"2026-12-31","label":"Press release No. 177/2026; tests 21–23 October 2026","desc":"TRAI publishes field results from a 334.9 km drive and seven hotspots, measuring coverage, voice-call performance, data speed, latency, jitter and packet loss for operators. The observations apply to tested locations and periods, not all of Haryana.","url":"https://www.trai.gov.in/sites/default/files/2026-12/PR_No177of2026.pdf","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-6","library_import":true},{"title":"Constitution of the Delimitation Commission under the Delimitation Act, 2026","authority":"Ministry of Law and Justice / Legislative Department","category":"Gazette","date":"2026-12-30","label":"Gazette issue and notification dated 30 December","desc":"S.O. 7024(E) constitutes the Commission under section 3 of the Act, with a retired Supreme Court judge as chairperson, the Chief Election Commissioner and relevant State Election Commissioners as ex-officio members. Its term is two years from publication. Verified in the indexed official Gazette PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279174.pdf","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-7","library_import":true},{"title":"Draft amendments to medical institution faculty qualification regulations, 2026","authority":"National Medical Commission","category":"Gazette","date":"2026-12-28","label":"Draft Gazette dated 28 December; electronic identifier 29 December","desc":"The draft proposes a faculty age ceiling of 75 and changes to provisions on dental department appointments and qualifying senior-resident experience. It invites objections and suggestions for 30 days from public availability. The proposal is not a final operative amendment. Verified in the indexed Gazette PDF.","url":"https://egazette.gov.in/WriteReadData/2026/279142.pdf","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-8","library_import":true},{"title":"Rajasthan divisional pension adalat for family pensioners on 20 January 2027","authority":"Rajasthan Finance (Pension) Department","category":"State Order","date":"2026-12-29","label":"Department circular and listing dated 29 December; event 20 January 2027","desc":"The department directs divisional-level pension grievance hearings for pending family pension and service-death cases on 20 January. Affected pensioners may submit the prescribed grievance form to relevant department, regional pension or treasury offices by 5 January 2027.","url":"https://finance.rajasthan.gov.in/PDFDOCS/PENSION/15318.pdf","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-9","library_import":true},{"title":"Delhi State Cancer Institute director recruitment: deputation corrigendum","authority":"Department of Health and Family Welfare, Government of NCT of Delhi","category":"State Notice","date":"2026-12-31","label":"Department listing dated 31 December; original advertisement 2 December","desc":"The corrigendum clarifies that eligible officers holding analogous regular posts may apply through the proper channel for consideration on deputation under the 2025 recruitment rules. The closing date remains 16 January 2027 at 5 pm.","url":"https://health.delhi.gov.in/sites/default/files/Health/circulars-orders/complete_pdf_for_uploading_on_website.pdf","direct":true,"first":"2027-01-01","last":"2027-01-01","id":"NEWS-20270101-10","library_import":true},{"title":"Telecommunications (Television, Radio and Associated Services) Rules, 2026","authority":"Ministry of Information and Broadcasting","category":"Gazette","date":"2026-12-31","label":"Gazette G.S.R. 1137(E), 31 December; ministry listing 1 January 2027; effective on Gazette publication","desc":"The notified rules consolidate authorisation for television, radio and related broadcasting services under the Telecommunications Act, 2023, including online regulatory processing. Rule 1 provides for commencement on Gazette publication. Verified in the official ministry-hosted Gazette PDF.","url":"https://mib.gov.in/sites/default/files/2027-01/279208.pdf","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-1","library_import":true},{"title":"Ayushman Bharat health coverage and digital health records: 2026 review","authority":"PIB / Government of India","category":"Report","date":"2027-01-01","label":"PIB backgrounder published 1 January 2027","desc":"The review reports over 50 crore Ayushman cards, more than 99 crore Ayushman Bharat Health Accounts and digital health-record exchange under ABDM with revocable, time-limited patient consent. These are reported programme figures, not a new Aadhaar requirement.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2358050","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-2","library_import":true},{"title":"MHA review of digital monitoring dashboard and launch of e-Samanvay","authority":"Ministry of Home Affairs / PIB","category":"Governance","date":"2027-01-01","label":"PIB release and review 1 January 2027","desc":"The ministry reports 40 of more than 60 operational portals connected for real-time monitoring, with role-based access, single sign-on and two-factor authentication. It also announces e-Samanvay for tracking compliance with state review-meeting directions.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2358136","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-3","library_import":true},{"title":"SAJAG dashboard for consumer grievances and National Consumer Helpline","authority":"Department of Consumer Affairs / PIB","category":"Governance","date":"2027-01-01","label":"PIB release 1 January 2027; refund figures through 30 November 2026","desc":"The new dashboard monitors grievance status, refunds and geographic trends, and flags abnormal increases in complaints for early intervention. The department reports over ₹165 crore in refunds facilitated between 25 April 2025 and 30 November 2026.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2358155","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-4","library_import":true},{"title":"Rural drinking-water digital public infrastructure and village identifiers: 2026 review","authority":"Department of Drinking Water and Sanitation / PIB","category":"Report","date":"2027-01-01","label":"PIB year-end review published 1 January 2027","desc":"The department describes Sujalam Bharat digital infrastructure, geo-tagging of rural drinking-water assets, Sujal Gaon IDs and community feedback mechanisms under Jal Jeevan Mission 2.0. These are infrastructure and village identifiers, not individual Aadhaar numbers.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2358332","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-5","library_import":true},{"title":"Proposed revision of third-party motor insurance premiums and driving record incentives","authority":"Ministry of Road Transport and Highways / PIB","category":"Policy","date":"2027-01-01","label":"PIB proposal announcement 1 January 2027; not final rules","desc":"The ministry proposes premium discounts for driving records without relevant offences, surcharges for specified violations, and revised long-term third-party policy categories. Stakeholder feedback is to be considered before finalisation; the release does not establish an operative premium change.","url":"https://www.pib.gov.in/PressReleseDetailm.aspx?PRID=2358288","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-6","library_import":true},{"title":"Delhi Dr. Baba Saheb Ambedkar Hospital junior resident recruitment: identity verification options","authority":"Dr. Baba Saheb Ambedkar Hospital and Medical College, Government of NCT of Delhi","category":"State Notice","date":"2027-01-01","label":"Advertisement dated 1 January; interviews 5–6 January 2027","desc":"The advertisement invites applications for 15 provisional ad hoc junior resident posts and specifies interview identification by Aadhaar card, voter ID or passport. Aadhaar is one of the listed alternatives, not the sole acceptable identity document.","url":"https://health.delhi.gov.in/sites/default/files/Health/circulars-orders/wbsha.pdf","direct":true,"first":"2027-01-02","last":"2027-01-02","id":"NEWS-20270102-7","library_import":true}]''')
REVIEWED_LIBRARY_BY_ID={r['id']:r for r in REVIEWED_LIBRARY_RECORDS}
def reviewed_library(r):
    return r==REVIEWED_LIBRARY_BY_ID.get(r.get('id'))
def merge_library(data):
    items=data['items']
    known={key(r) for r in BASE['docs']} | {key(r) for r in items}
    byid={r['id']:r for r in items}
    included=[]
    for r in REVIEWED_LIBRARY_RECORDS:
        assert r['library_import'] is True and govt(host(r['url'])) and r['url'].startswith('https://')
        assert title_ok(r['title'])
        if r['id'] in byid:
            assert reviewed_library(byid[r['id']]), 'Library record ID conflict'
        elif key(r) not in known:
            items.append(dict(r));known.add(key(r));byid[r['id']]=r
        if r['id'] in byid:included.append(r['id'])
    data['library_sync']={'edition':max((r['first'] for r in REVIEWED_LIBRARY_RECORDS if r['id'] in included),default=''),'count':len(included),'ids':included,'scope':'Reviewed public evidence; not an automatic Aadhaar source check'}
    return data

def build(old,homes,results,started):
    labels={'data.gov.in':'Open Government Data Platform India','pgportal.gov.in':'Centralised Public Grievance Redress and Monitoring System','s3waas.gov.in':'Secure, Scalable and Sugamya Website as a Service'}
    directory=[dict(r,title=labels.get(domain(r['url']),r['title'])) for r in old['items'] if r.get('dir') and permitted(r['url'])]
    known={key(r) for r in BASE['docs']};saved={};health=[];added=0
    for r in old['items']:
        if r.get('dir') or reviewed_library(r) or not matches(r) or not permitted(r['url']) or not title_ok(r['title']):continue
        if key(r) not in known:saved[key(r)]=r
    def keep(org,cat,source,entry):
        nonlocal added
        t,url,d=entry
        if not permitted(url) or not permitted(source) or not title_ok(t):return
        item=dict(title=t,url=url,source=source,category=cat,authority=org,date=d,label=('Uploaded' if org=='UIDAI' else 'Order dated' if org=='DoPT' else 'Published'),direct=(url!=source or url.lower().endswith('.pdf') or domain(url)=='pib.gov.in'),dir=False,region='',first=DAY,last=DAY)
        k=key(item)
        if k in known:return
        if k in saved:saved[k]['last']=DAY;return
        item['id']='AUTO-'+hashlib.sha256(k.encode()).hexdigest()[:20]
        saved[k]=item;added+=1
    previous={s['name']:s for s in old.get('health',[])}
    for f,(log,rows) in zip(FEEDS,results):
        log['ok']=DAY if log['mode']=='listing' else previous.get(log['name'],{}).get('ok','')
        health.append(log)
        for entry in rows:
            src=log['url']
            if entry[1] in log.get('notificationURLs',[]):src=f[3][2]
            keep(f[0],f[1],src,entry)
        log.pop('notificationURLs',None)
    # Manually reviewed records are independent of live crawler health.
    for org,cat,t,u,d in [
        ('PIB','Press release','UIDAI opens an Aadhaar Seva Kendra in Mahisagar, Gujarat','https://www.pib.gov.in/PressReleasePage.aspx?PRID=2354342&lang=2&reg=48','2026-12-23'),
        ('DoPT','Government notices','Aadhaar Enabled Biometric Attendance System and punctuality instructions','https://documents.doptcirculars.nic.in/D2/D02est/Punctualityinstructionsdated15062024Yt59z.pdf','2024-06-15')]:
        if not any(x['url']==u for x in BASE['docs']):
            keep(org,cat,u,(t,u,d))
    last=old.get('sites',{});sites={}
    for h,(status,rows,url) in sorted(homes.items()):
        sites[h]=[status,len(rows),DAY if status=='read' else last.get(h,['',0,''])[2]]
        for entry in rows:keep(h,'Public notice',url,entry)
    if set(sites)!=set(source_list(old)):raise ValueError('Incomplete pass')
    stats=Counter(x[0] for x in sites.values())
    if stats['read']<max(1,old.get('stats',{}).get('read',0)//2) or not any(x['mode']=='listing' for x in health):raise ValueError('No usable sources. Keep last deployment.')
    ready=[x['name'] for x in health if x['mode']=='listing']
    failed=[x['name'] for x in health if x['mode']!='listing']
    history=old.get('history',[])
    summary=dict(date=DAY,checked=ready,failed=failed,visited=len(sites),read=stats['read'],found=sum(bool(x[1]) for x in sites.values()),added=sum(x['first']==DAY for x in saved.values()))
    history=[summary]+[h for h in history if h['date']!=DAY and 'visited' in h][:89]
    print('Sources:',dict(stats),'New records:',added,'Sites checked:',len(sites), flush=True)
    return dict(parser=4,version=2,edition=DAY,started=started,finished=now(),sites=sites,stats=dict(stats),history=history,health=health,items=directory+sorted(saved.values(),key=lambda x:(x.get('first',''),x['id']),reverse=True))
def refresh(old,mode):
    start=now()
    hosts=source_list(old)
    partial=mode in ('feeds','retry')
    if partial and set(old.get('sites',{}))!=set(hosts):raise ValueError('No complete baseline')
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as feeds:
        tasks=[feeds.submit(check_feed,f) for f in FEEDS]
        if mode=='merge':
            homes={}
            for i in range(SHARDS):
                part=json.loads(Path('parts/part-%d.json'%i).read_text('utf8'))
                if set(part['rows']) & set(homes):raise ValueError('Duplicate host')
                start=min(start,part['started'])
                homes.update(part['rows'])
            if set(homes)!=set(hosts):raise ValueError('Missing host')
        elif partial:
            homes={h:(s[0],[],'') for h,s in old['sites'].items()}
            retried={h for h,s in old['sites'].items() if mode=='retry' and s[0] in RETRYABLE}
            if retried:homes.update(collect(sorted(retried),30))
        else:homes=collect(hosts,36)
        results=[f.result() for f in tasks]
    data=build(old,homes,results,old['started'] if partial else start)
    if partial:
        for h,s in old['sites'].items():
            if h not in retried:data['sites'][h]=s
        data['history'][0]['found']=sum(bool(s[1]) for s in data['sites'].values())
    data['directoryFinished']=old.get('directoryFinished',old['finished']) if partial else data['finished']
    event=os.environ.get('GITHUB_EVENT_NAME','local')
    run=os.environ.get('GITHUB_RUN_ID','')
    data['run']={'event':event,'id':run,'scope':mode,'cron':os.environ.get('SCHEDULE_CRON','')}
    if not partial:
        recovered=sum(prev[0]!='read' and data['sites'][h][0]=='read' for h,prev in old.get('sites',{}).items() if h in data['sites'])
        lost=sum(prev[0]=='read' and data['sites'][h][0]!='read' for h,prev in old.get('sites',{}).items() if h in data['sites'])
        data['comparison']=dict(previous=old.get('directoryFinished',old.get('finished','')),recovered=recovered,newlyUnavailable=lost)
    if 'scheduled' in old:data['scheduled']=old['scheduled']
    if event=='schedule' and not partial and run.isdigit():
        data['scheduled']={'id':run,'date':DAY,'cron':data['run']['cron']}
    return data

def validate(data):
    expected=source_list(data)
    assert set(expected)==set(data['sites'])
    assert Counter(x[0] for x in data['sites'].values())==data['stats']
    assert data['stats'].get('read',0)>0
    assert len(data['health'])==len(FEEDS)
    assert [x['name'] for x in data['health']]==[f[0]+' · '+f[1] for f in FEEDS]
    for row in data['health']:
        assert row['mode'] in ('listing','reference','unavailable')
        assert permitted(row['url']) and all(permitted(a['url']) for a in row['attempts'])
        if row.get('alternate'):assert permitted(row['alternate']['url'])
    history=data['history'][0]
    assert history['visited']==len(expected) and history['read']==data['stats']['read']
    assert history['found']==sum(bool(s[1]) for s in data['sites'].values())
    assert history['checked']==[x['name'] for x in data['health'] if x['mode']=='listing']
    assert history['failed']==[x['name'] for x in data['health'] if x['mode']!='listing']
    assert len({x['id'] for x in data['items']})==len(data['items'])
    for item in data['items']:
        assert (permitted(item['url']) or reviewed_library(item)) and title_ok(item['title'])
        if item.get('library_import'):assert reviewed_library(item)
        if item.get('source'):assert permitted(item['source'])

def publish(data):
    data=merge_library(data)
    validate(data)
    expected=source_list(data)
    assert len(expected)==len(data['sites']) and set(expected)==set(data['sites'])
    assert data['version']==2 and sum(data['stats'].values())==len(expected)
    assert len(data['health'])==len(FEEDS) and len({x['id'] for x in data['items']})==len(data['items'])
    for r in data['items']:
        assert (reviewed_library(r) or (permitted(r['url']) and (r.get('dir') or matches(r)))) and (not r.get('source') or permitted(r['source']))
    for x in data['health']:
        print(x['name'],x['mode'],x['seen'],'entries,',x['matches'],'Aadhaar matches.',[a['status'] for a in x.get('attempts',[])])
    print('Coverage',data['history'][0])
    out=Path('public');out.mkdir(exist_ok=True)
    final=re.sub(r'^const DAILY=.*;$',lambda m:'const DAILY='+js(data)+';',T,count=1,flags=re.M)
    assert json.loads(re.search(r'^const DAILY=(.*);$',final,re.M)[1])==data
    final=final.replace("+' IST</div><div class=\"totals\">", "+'</div><div class=\"totals\">")
    final=final.replace("e(x.name)+'</span>", "e(x.name)+(x.scope?' · '+e(x.scope):'')+'</span>")
    final=final.replace("x.attempts.map(a=>", "(x.alternate?'<p>'+L('Alternate collection only','वैकल्पिक संग्रह')+' · '+ext(x.alternate.url,x.alternate.name)+' ('+N(x.alternate.seen)+')</p>'+(x.alternate.titles||[]).map(t=>'<p>• '+e(t)+'</p>').join(''):'')+x.attempts.map(a=>")
    final=final.replace("+'</div><div class=\"totals\">", "+'</div>'+runInfo()+'<div class=\"totals\">")
    final=final.replace('function monitor(){','''function runInfo(){
 const r=DAILY.run;
 if(!r||!/^\\d+$/.test(r.id))return '';
 const msg=r.event==='schedule'?L('Scheduled','निर्धारित'):r.event==='workflow_dispatch'?L('Manual','मैनुअल'):L('Push','पुश');
 return '<p>'+msg+' · '+e(r.scope)+' · '+e(ist(DAILY.finished))+' · <a target="_blank" rel="noopener noreferrer" href="https://github.com/aadhaar-library/aadhaar-library.github.io/actions/runs/'+r.id+'">GitHub #'+r.id+'</a></p>';
}
function monitor(){''')
    # The Aadhaar search and automatic index must not imply that general imports are Aadhaar records.
    final=final.replace("...feed.items.filter(x=>!x.dir)", "...feed.items.filter(x=>!x.dir&&!x.library_import)")
    final=final.replace('function monitor(){', '''function libraryImports(){
 const rows=DAILY.items.filter(x=>x.library_import);
 if(!rows.length)return '';
 return '<section class="panel report" id="library-imports"><h3>'+L('Reviewed public evidence · Library imports','सत्यापित सरकारी साक्ष्य · लाइब्रेरी से')+'</h3><p>'+N(rows.length)+' · '+L('Latest reviewed Library edition: ','नवीनतम सत्यापित लाइब्रेरी संस्करण: ')+e(fmt(DAILY.library_sync.edition))+' · '+L('Reviewed imports are separate from automated Aadhaar source checks.','सत्यापित आयात स्वचालित आधार स्रोत जाँच से अलग हैं।')+'</p>'+rows.map(r=>'<details class="sourceRow"><summary><span>'+e(r.title)+'</span><span>'+e(fmt(r.date))+'</span></summary><p>'+e(r.authority)+' · '+e(r.label)+' '+e(fmt(r.date))+'</p><p>'+e(r.desc)+'</p><p>'+ext(r.url,L('Official source','आधिकारिक स्रोत'))+'</p></details>').join('')+'</section>';
}
function monitor(){''')
    final=final.replace("if(view==='updates')list=monitor()+list;", "if(view==='updates')list=monitor()+libraryImports()+list;")
    (out/'index.html').write_text(final,encoding='utf8')
    (out/'updates.json').write_text(js(data),encoding='utf8')
    (out/'coverage.json').write_text(js({k:data[k] for k in ['started','finished','stats','health','history','run','directoryFinished','scheduled','comparison','library_sync'] if k in data}),encoding='utf8')
    PRIOR.write_text(json.dumps(data,ensure_ascii=False,indent=1)+'\n',encoding='utf8')
def tests():
    assert len(BASE['directory']['list'])>=3254
    assert all(not permitted(url) for url in ['http://uidai.gov.in/','https://uidai.gov.in.fake.com','https://127.0.0.1','https://x@uidai.gov.in','https://uidai.gov.in:444','https://uidai.gov.in/?token=123'])
    assert not resolve('https://uidai.gov.in','https://pib.gov.in/')
    assert not title_ok('Please share 1111 2222 3333')
    assert not relevant('General court calendar') and relevant('Aadhaar update') and relevant('आधार कार्ड')
    assert '<' not in js({'title':'</script>'})
    p='<html><title>Official website</title><p>Notices</p><a href="/one.pdf">New Aadhaar update</a><a href="/two">Other news</a><a href="https://example.org">Aadhaar scam</a></html>'
    assert len(parse_home('https://uidai.gov.in/',p))==1
    m=listing('pib','https://pib.gov.in/rss','<rss><channel><item><title>New UIDAI notice today</title><link>https://www.pib.gov.in/PressReleasePage.aspx?PRID=1234</link></item></channel></rss>')
    assert m[1]==1 and len(m[2])==1
    assert listing('pib','https://www.pib.gov.in/AllRelease.aspx','<a href="/PressReleasePage.aspx?PRID=3456">Other official news</a>')[2]==[]
    assert listing('law','https://www.indiacode.nic.in/','PDF')[0]=='reference'
    print('Safety, filtering and source parser tests passed')

def regression():
    from unittest.mock import patch
    def reject(fn):
        try:fn()
        except (Skip,ValueError,AssertionError):return
        raise AssertionError('Unexpected success')
    assert not permitted('https://foo.gov.in.evil.net/') and not permitted('https://uidai.gov.in/%252flogin')
    assert not resolve('https://www.sci.gov.in/','//unrelated.gov.in/file.pdf')
    assert resolve('https://www.indiacode.nic.in/','https://indiacode.gov.in/')=='https://indiacode.gov.in/'
    assert sensitive('List of beneficiaries whose Aadhaar details are missing')
    for ip in ('127.0.0.1','10.0.0.2','169.254.169.254','224.0.0.1'):
        with patch.object(socket,'getaddrinfo',return_value=[(0,0,0,0,(ip,443))]):reject(lambda:address('uidai.gov.in'))
    reject(lambda:parse_home('https://uidai.gov.in/','<html>Login</html>'))
    reject(lambda:listing('pib','https://pib.gov.in/','<rss><channel></channel></rss>'))
    reject(lambda:listing('dopt','https://dopt.gov.in/','<html><script>Title: Sample</script></html>'))
    reject(lambda:listing('court','https://www.sci.gov.in/','<title>Access denied</title>'))
    m=listing('dopt','https://doptcirculars.nic.in/HindiCircular.aspx?Circular=O','<tr><td>15/06/2024</td><td>AEBAS instructions</td><td><a href="https://documents.doptcirculars.nic.in/D2/file.pdf">PDF</a></td></tr>')
    assert m[1]==1 and m[2][0][2]=='2024-06-15'
    with patch(__name__+'.load',side_effect=Skip('HTTP 403')):
        bad,_=check_feed(FEEDS[0])
        assert bad['mode']=='unavailable' and bad['seen']==0 and not bad.get('alternate')
    with patch(__name__+'.load',side_effect=[Skip('HTTP 403'),('https://uidai.gov.in/en/acts','<p>Aadhaar Act legal material | English</p><div>Uploaded On</div><span>23-12-2026</span>')]):
        alt,_=check_feed(FEEDS[2])
        assert alt['mode']=='unavailable' and alt['alternate']['seen']==1
    with patch(__name__+'.load',return_value=('https://indiacode.gov.in/','PDF')):
        assert check_feed(FEEDS[2])[0]['mode']=='reference'
    with patch(__name__+'.scan_home',side_effect=[('timeout',[],''),('read',[],'https://uidai.gov.in/')]) as check,patch.object(time,'sleep'):
        assert collect(['uidai.gov.in'],1)['uidai.gov.in'][0]=='read' and check.call_count==2
    assert listing('dopt',FEEDS[5][3][0],'<h1>Orders and Notices</h1><span>Title: DoPT update</span><p>Published Date: 12.06.2026</p>')[1]==1
    reject(lambda:dopt_render('https://example.com/'))
    for code in (401,429,503):
        robots.clear()
        with patch(__name__+'.request',return_value=(code,'','')) as fetch:
            assert scan_home('uidai.gov.in',True)[0]!='read' and fetch.call_count==1
    robots.clear()
    demo='<html><title>Information</title>Official portal <p>New announcements</p> <a href="/one">News</a><a href="/two">Notices</a></html>'
    with patch(__name__+'.request',side_effect=[(403,'',''),(200,'text/html',demo)]):
        assert scan_home('uidai.gov.in')[0]=='read'
    robots.clear()
    with patch(__name__+'.request',side_effect=[(403,'',''),(403,'','')]) as fetch:
        assert scan_home('uidai.gov.in',True)[0]=='HTTP 403' and fetch.call_count==2
    robots.clear()
    with patch(__name__+'.request',return_value=(200,'text/plain','User-agent: *\nDisallow: /')) as fetch:
        assert scan_home('uidai.gov.in',True)[0]=='robots exclusion' and fetch.call_count==1
    robots.clear()
    baseline=read()
    if baseline.get('version')==2:
        validate(baseline)
        import copy
        merged=merge_library(copy.deepcopy(baseline))
        validate(merged)
        assert merge_library(copy.deepcopy(merged))==merged
        assert all(r in merged['items'] for r in baseline['items'])
        assert merged['library_sync']['count']==sum(reviewed_library(r) for r in merged['items'])
        assert not reviewed_library(dict(REVIEWED_LIBRARY_RECORDS[0],url='https://example.com/'))
        assert not relevant('General court calendar')
        reject(lambda:validate(dict(baseline,stats={'read':3257})))
        reject(lambda:validate(dict(baseline,sites={})))
        homes={h:(r[0],[],'') for h,r in baseline['sites'].items()}
        reject(lambda:build(baseline,homes,[(dict(name=o+' · '+c,mode='unavailable'),[]) for o,c,*_ in FEEDS],now()))
    print('Regression checks passed: hosts, private data, status, retries, rollback, coverage')
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for arg in ('test','feeds','retry','build','merge'):a.add_argument('--'+arg,action='store_true')
    a.add_argument('--shard',type=int)
    args=a.parse_args()
    tests()
    if args.test:regression()
    elif args.shard is not None:shard(read(),args.shard)
    else:
        data=read()
        if args.build and data.get('version')==2:
            if data.get('parser')!=4:data=refresh(data,'feeds')
        else:data=refresh(data,'merge' if args.merge else 'retry' if args.retry else 'feeds' if args.feeds else 'full')
        publish(data)
