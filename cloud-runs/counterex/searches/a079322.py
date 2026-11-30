# Exact target OMA.S_oeis_a079322.main: for all n>3, not Prime(prod_{k=2..n} k^k + 1)
# Test: gmpy2.is_prime (BPSW + 25 MR rounds). Any hit would be a probable prime only.
# Prints a progress line after each n so a timeout still leaves the checked range on record.
import gmpy2, sys, time
N=int(sys.argv[1]); P=gmpy2.mpz(1); t=time.time(); hits=[]
for n in range(2,N+1):
    P*=gmpy2.mpz(n)**n
    if n>3:
        if gmpy2.is_prime(P+1, 25): hits.append(n); print("PROBABLE PRIME n=%d digits=%d"%(n,len(str(P+1))),flush=True)
        print("done n=%d digits=%d t=%.0fs"%(n,P.num_digits(10),time.time()-t),flush=True)
print("checked n=4..%d: probable primes at %s (%.0fs)"%(N,hits,time.time()-t))
