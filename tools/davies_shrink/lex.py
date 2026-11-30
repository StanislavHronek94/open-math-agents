import re,sys
SUB=set('₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ')
def is_letterlike(c):
    o=ord(c)
    return ((0x3b1<=o<=0x3c9 and o!=0x3bb) or (0x391<=o<=0x3A9 and o not in (0x3A0,0x3A3)) or (0x3ca<=o<=0x3fb) or (0x1f00<=o<=0x1ffe) or (0x2100<=o<=0x214f) or (0x1d49c<=o<=0x1d59f))
def id_start(c): return c.isascii() and (c.isalpha() or c=='_') or (not c.isascii() and is_letterlike(c))
def id_rest(c): return id_start(c) or (c.isascii() and (c.isdigit() or c in "'!?")) or c in SUB
def components(s):
    """yield (start,end) spans of identifier components (not preceded by ident char)"""
    i=0;n=len(s)
    while i<n:
        c=s[i]
        if c=='«':
            j=s.find('»',i); yield (i,j+1,True); i=j+1; continue
        if id_start(c):
            j=i+1
            while j<n and id_rest(s[j]): j+=1
            yield (i,j,False); i=j; continue
        if c.isdigit():
            j=i+1
            while j<n and (s[j].isalnum() or s[j]=='_' ): j+=1
            i=j; continue
        i+=1
