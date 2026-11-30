import re,sys
inp,out=sys.argv[1],sys.argv[2]
s=open(inp,encoding='utf-8').read()
KW='rw|rwa|simp|only|simp_rw|dsimp|simpa|linarith|nlinarith|norm_num|field_simp|push_cast|filter_upwards|nth_rewrite|nth_rw|rw_mod_cast|simp_all|exact|refine|obtain|with|rintro|use|using|apply|convert|intro|exact_mod_cast|positivity|gcongr|constructor|calc|have|show|from|at'
def fix(l):
    if l.startswith('import') or 'OMA.solution' in l: return l
    ind=len(l)-len(l.lstrip(' ')); t=l[ind:]
    t=re.sub(r'(?<=[λ∑∏∀∃∫¬⋃⋂]) (?=[\w(Ͱ-Ͽἀ-῿℀-⅏⟨])',lambda m:'',t)
    t=re.sub(r'(?<![\w.\'])('+KW+r') (?=[\[⟨(])',r'\1',t)
    t=re.sub(r'(?<=[\])⟩]) (?=(at|using|with|generalizing)(?![\w\'.]))','',t)
    return ' '*ind+t
r='\n'.join(fix(l) for l in s.split('\n'))
open(out,'w',encoding='utf-8').write(r); print(len(r.encode()))
