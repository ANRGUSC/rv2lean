#include <stdint.h>
typedef uint8_t u8; typedef uint32_t u32;
/* Reviewer's own loops for pull request 57. Not for merging. */
void cc2lean_dye(u8*p,u32 n){for(u32 i=0;i<n;i++)p[i]=0x21;}
void cc2lean_shy(u8*p,u32 n){for(u32 i=0;i+1<n;i++)p[i]=0x21;}
void cc2lean_less(u8*p,u32 n){u32 m=n-16;for(u32 i=0;i<m;i++)p[i]=3;}
void cc2lean_incl(u8*p,u32 n){for(u32 i=0;i<=n;i++)p[i]=5;}
void cc2lean_twin(const u8*a,u32 n,const u8*b,u32 m,u8*p,u8*q){
  for(u32 i=0;i<n;i++)p[i]=a[i]+1;
  for(u32 i=0;i<m;i++)q[i]=b[i]^9;
}
/* a counter whose start value shows, next to a word that is written first */
void cc2lean_tick(u8*p,u32 n,u8*q,u32 m,u8*r){
  static struct{volatile u32 near;volatile u32 hits;}t;
  t.near=n; t.hits++;
  for(u32 i=0;i<n;i++)p[i]=1;
  for(u32 i=0;i<m;i++)q[i]=2;
  r[0]=(u8)t.hits;
}
void cc2lean_stamp(u8*p,u32 n,u8*q,u32 m){
  for(u32 i=0;i<n;i++)p[i]=4;
  for(u32 i=0;i<m;i++)q[i]=6;
  __asm__ volatile("":::"memory");
  p[2]=9;
}
