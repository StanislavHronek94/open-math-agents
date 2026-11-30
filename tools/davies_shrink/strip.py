import re,sys
def strip_comments(src):
    out=[];i=0;n=len(src);depth=0
    while i<n:
        if src.startswith('/-',i): depth+=1;i+=2;continue
        if depth:
            if src.startswith('-/',i): depth-=1;i+=2
            else: i+=1
            continue
        if src.startswith('--',i):
            j=src.find('\n',i); i=n if j<0 else j; continue
        out.append(src[i]);i+=1
    return ''.join(out)
if __name__=='__main__':
    s=strip_comments(open(sys.argv[1],encoding='utf-8').read())
    lines=[l.rstrip() for l in s.split('\n')]
    lines=[l for l in lines if l.strip()]
    t='\n'.join(lines)+'\n'
    if len(sys.argv)>2: open(sys.argv[2],'w',encoding='utf-8').write(t)
    b=lambda x: len(x.encode())
    lead=sum(len(l)-len(l.lstrip(' ')) for l in lines)
    inner=sum(len(re.findall(r'(?<=\S) +(?=\S)',l.strip())) for l in lines)
    innerextra=sum(sum(len(m)-1 for m in re.findall(r'(?<=\S) {2,}(?=\S)',l.strip())) for l in lines)
    print('bytes',b(t),'lines',len(lines),'lead',lead,'innerspaces(runs)',inner,'inner extra',innerextra)
