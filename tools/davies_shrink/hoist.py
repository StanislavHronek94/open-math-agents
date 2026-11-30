import re,sys
inp,out=sys.argv[1],sys.argv[2]
L=open(inp,encoding='utf-8').read().split('\n')
def ind(l): return len(l)-len(l.lstrip(' '))
changed=True; n=0
while changed:
    changed=False
    res=[];i=0
    while i<len(L):
        l=L[i]
        if (l.endswith(':=by') or l.endswith(' by') or l.endswith('(by') or l.endswith('=>by') or l.strip()=='by') and i+1<len(L) and not l.startswith('import'):
            pi=ind(l); c=L[i+1]; ci=ind(c)
            nxt=L[i+2] if i+2<len(L) else ''
            if ci>pi and (i+2>=len(L) or ind(nxt)<=pi) and not re.match(r'\s*(·|\||case\b|next\b|calc\b|_)',c):
                res.append(l+' '+c.lstrip(' ')); i+=2; n+=1; changed=True; continue
        res.append(l); i+=1
    L=res
t='\n'.join(L); open(out,'w',encoding='utf-8').write(t); print('hoisted',n,'bytes',len(t.encode()))
