import re,sys
inp,out=sys.argv[1],sys.argv[2]
L=open(inp,encoding='utf-8').read().split('\n')
OPEN='([{⟨⦃';CLOSE=')]}⟩⦄'
HDR=re.compile(r'^(\s*)((?:@\[\w+\] ?)?(?:lemma|theorem|def|abbrev|instance|structure|noncomputable def|noncomputable abbrev) \S+|(?:·)?have \S+|let \S+)')
def proc_header(lines_text):
    # lines_text: list of strings forming header; process until depth-0 ':' found
    res=[];done=False;depth=0
    for t in lines_text:
        if done: res.append(t); continue
        o=[];i=0
        while i<len(t):
            c=t[i]
            if c in OPEN: depth+=1
            elif c in CLOSE: depth-=1
            elif c==':' and depth==0: done=True; o.append(t[i:]); break
            if c==' ' and depth==0 and o and o[-1] in CLOSE and i+1<len(t) and t[i+1] in '({[⦃':
                i+=1; continue
            o.append(c); i+=1
        res.append(''.join(o) if not done else ''.join(o))
    return res
i=0;cnt=0
while i<len(L):
    l=L[i]
    if 'OMA.solution' in l or l.startswith('import'): i+=1; continue
    m=HDR.match(l)
    if m:
        ind=len(m.group(1))
        j=i+1
        # header continuation lines: deeper indented, until line containing ':=' processed
        block=[l]
        while ':=' not in block[-1] and j<len(L) and len(L[j])-len(L[j].lstrip(' '))>ind:
            block.append(L[j]); j+=1
        new=proc_header(block)
        cnt+=sum(len(a)-len(b) for a,b in zip(block,new))
        L[i:j]=new; i=j; continue
    i+=1
r='\n'.join(L); open(out,'w',encoding='utf-8').write(r); print(cnt,len(r.encode()))
