#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
ll pi(ll n){ if(n<2) return 0; ll r=(ll)sqrtl((long double)n); while(r*r>n) r--; while((r+1)*(r+1)<=n) r++;
 ll *S=malloc((r+2)*sizeof(ll)), *L=malloc((r+2)*sizeof(ll)); // S[i]=count(i) small, L[i]=count(n/i)
 for(ll i=1;i<=r;i++){ S[i]=i-1; L[i]=n/i-1; }
 for(ll p=2;p<=r;p++){ if(S[p]==S[p-1]) continue; ll sp=S[p-1]; ll p2=p*p;
   ll lim = r < n/p2 ? r : n/p2;
   for(ll i=1;i<=lim;i++){ ll d=i*p; ll v = d<=r ? L[d] : S[n/d]; L[i]-= v-sp; }
   for(ll v=r; v>=p2; v--) S[v]-= S[v/p]-sp; }
 ll res=L[1]; free(S); free(L); return res; }
int main(int c,char**v){ for(int i=1;i<c;i++){ ll x=atoll(v[i]); printf("%lld\n",pi(x)); } }
