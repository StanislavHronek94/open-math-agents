import re,sys,os
src=sys.argv[1]; out=sys.argv[2]
parts=[('R1',None),('R1H1R1',None),('R1H3R1',None),('L111','leaf111'),('L112','leaf112'),('L2','leaf2'),('L131','leaf131'),('L132','leaf132')]
o=['import FormalConjectures.ErdosProblems.«704»','import Mathlib','']
for p,leaf in parts:
    s=open(os.path.join(src,p+'.lean'),encoding='utf-8').read()
    lines=[l for l in s.split('\n') if not re.match(r'\s*import\b',l)]
    s='\n'.join(lines)
    if leaf:
        assert s.count('theorem OMA.solution')==1,p
        s=s.replace('theorem OMA.solution','theorem Checked.'+leaf)
    o.append('section'); o.append(s); o.append('end'); o.append('')
o.append('''open OMA in
theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.davies_lower :=
  R_Erdos704_erdos_704_variants_davies_lower_R1.main
    (R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.main Checked.leaf111 Checked.leaf112)
    Checked.leaf2
    (R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.main Checked.leaf131 Checked.leaf132)
''')
open(out,'w',encoding='utf-8').write('\n'.join(o))
