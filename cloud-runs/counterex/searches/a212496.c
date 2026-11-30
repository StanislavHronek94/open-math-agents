// a(n)=sum_{k=1..n} (-1)^(k+Omega(k)); b(n)=sum (-1)^(k+Omega(k))/k
// Checks conj1: a(n)>0 for n>4; conj2: a(n)>sqrt(n) for n>324; conj5: b(n) < -1/sqrt(n) for n>1
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){ long N=atol(argv[1]);
 unsigned char *om=calloc(N+1,1); uint32_t *rem=malloc((N+1)*4);
 for(long i=0;i<=N;i++) rem[i]=i;
 for(long p=2;p<=N;p++) if(rem[p]==p && om[p]==0){ // p prime
   for(long j=p;j<=N;j+=p){ while(rem[j]%p==0){rem[j]/=p; om[j]++;} }
 }
 long a=0; long double b=0; long mina1=1L<<62; long bad1=0,bad2=0,bad5=0; double worst2=1e18, worst5=-1e18; long w2n=0,w5n=0;
 for(long k=1;k<=N;k++){ int s=((k+om[k])%2==0)?1:-1; a+=s; b+=(long double)s/k;
   if(k>4 && a<=0){ if(bad1<5) printf("conj1 FAIL n=%ld a=%ld\n",k,a); bad1++;}
   if(k>324){ double r=a/sqrt((double)k); if(r<worst2){worst2=r;w2n=k;} if(a<=sqrt((double)k)){ if(bad2<5) printf("conj2 FAIL n=%ld a=%ld\n",k,a); bad2++;}}
   if(k>1){ long double r=b*sqrtl((long double)k); if(r>worst5){worst5=r;w5n=k;} if(b>=-1.0L/sqrtl((long double)k)){ if(bad5<5) printf("conj5 FAIL n=%ld b=%.15Lf\n",k,b); bad5++;}}
 }
 printf("N=%ld fails: c1=%ld c2=%ld c5=%ld; min a/sqrt(n) (n>324)=%f at %ld; max b*sqrt(n)=%f at %ld\n",N,bad1,bad2,bad5,worst2,w2n,(double)worst5,w5n);
}
