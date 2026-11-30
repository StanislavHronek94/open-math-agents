"""untype.py in.lean out.lean [blocked_decl_starts_file]: drop ':T' from 'have h:T:=term' (term not tactic)."""
import re,sys,json,os
inp,out=sys.argv[1],sys.argv[2]
blocked=set(json.load(open(sys.argv[3]))) if len(sys.argv)>3 and os.path.exists(sys.argv[3]) else set()
L=open(inp,encoding='utf-8').read().split('\n')
decl_start=[];cur=0
for i,l in enumerate(L):
    if l and not l[0].isspace(): cur=i
    decl_start.append(cur)
PAT=re.compile(r'have ([^\s:(){}\[\]]+):([^\n]*?):=(?!by)([^\n]*)')
cnt=0;sav=0;touched=set()
for i,l in enumerate(L):
    if decl_start[i] in blocked: continue
    m=PAT.search(l)
    if not m: continue
    T=m.group(2); rest=m.group(3).lstrip()
    if T.count('(')!=T.count(')') or T.count('[')!=T.count(']') or T.count('⟨')!=T.count('⟩'): continue
    if not rest or rest[0] in '⟨(.?' or re.match(r'(fun|show|by|Or|And|Iff|le_|lt_)\b',rest) or rest.startswith('le_') or rest.startswith('lt_'): continue
    if i+1<len(L) and len(L[i+1])-len(L[i+1].lstrip())>len(l)-len(l.lstrip()) and not rest: continue
    L[i]=l[:m.start()]+'have '+m.group(1)+':='+m.group(3)+l[m.end():]
    cnt+=1;sav+=len(T.encode())+1;touched.add(decl_start[i])
open(out,'w',encoding='utf-8').write('\n'.join(L))
json.dump(sorted(touched),open(out+'.touched.json','w'))
print(cnt,sav)
