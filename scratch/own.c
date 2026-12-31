#include <stdint.h>
typedef uint8_t u8; typedef uint32_t u32;
/* Reviewer's own functions for pull request 60. Not for merging. */
/* --- searches for the first 0 --- */
u32 cc2lean_walk(const u8*s){u32 i=0;while(s[i])i++;return i;}
u32 cc2lean_late(const u8*s){u32 i=1;while(s[i])i++;return i;}
u32 cc2lean_skip(const u8*s){u32 i=0;while(s[i])i+=2;return i;}
u32 cc2lean_semi(const u8*s){u32 i=0;while(s[i]!=';')i++;return i;}
u32 cc2lean_pair(const u8*a,const u8*b){u32 i=0;while(a[i])i++;return i+b[0];}
void cc2lean_wipe(u8*s,u8*t){u32 i=0;while(s[i])i++;for(u32 k=0;k<i;k++)t[k]=7;}
/* --- conditionals at the end of a path, with loops --- */
void cc2lean_flag(u8*p,u32 a,u32 b,u32 c){
  for(u32 i=0;i<a;i++)p[i]=1;
  for(u32 i=0;i<b;i++)p[a+i]=2;
  for(u32 i=0;i<c;i++)p[a+b+i]=3;
}
void cc2lean_pick(u8*p,u32 n,u8 a,u8 b,u8 c){
  u8 v; if(a)v=b?(c?1:2):3; else v=4;
  for(u32 i=0;i<n;i++)p[i]=v;
}
void cc2lean_dent(u8*p,u32 n,u32 k){
  for(u32 i=0;i<n;i++)p[i]=4;
  __asm__ volatile("":::"memory");
  p[k]=9;
}
void cc2lean_fork(u8*p,u32 n,u32 m,u8 a,u8 b){
  if(a){ if(b) for(u32 i=0;i<m;i++)p[i]=5; else for(u32 i=m;i<n;i++)p[i]=6; }
  else for(u32 i=0;i<n;i++)p[i]=0;
}
void cc2lean_tint(u8*p,u32 n,u8 a,u8 b){
  u8 x=a?0x11:0x22, y=b?0x40:0;
  for(u32 i=0;i<n;i++)p[i]^=x|y;
}
/* --- and without loops --- */
void cc2lean_grade(u8*p,u8 a,u8 b,u8 c){ if(a){ if(b) p[0]=c?1:2; else p[1]=3; } else p[2]=4; }
void cc2lean_edge(u8*p,u32 n,u8 a){ if(n>4){ p[4]=a; if(n>5) p[5]=a+1; } }
void cc2lean_tail3(u8*p,u32 n,u8 a){ p[0]=a<10?1:a<100?2:3; p[1]=(u8)n; }
/* second batch */
void cc2lean_rung(u8*p,u32 n,u8 a){ if(n>3){ p[3]=a; if(n>7){ p[7]=a+1; if(n>11) p[11]=a+2; } } }
void cc2lean_door(u8*p,u32 n,u8 a,u8 b){ if(n>2){ if(a){ if(b) p[2]=1; else p[1]=2; } else p[0]=3; } }
void cc2lean_four(u8*p,u32 a,u32 b){
  p[0]=8;
  for(u32 i=0;i<a;i++)p[1+i]=1;
  p[1+a]=7;
  for(u32 i=0;i<b;i++)p[2+a+i]=2;
}
void cc2lean_cut(const u8*s,u32 n,u8*p,u32 k){ u32 m=n<k?n:k; for(u32 i=0;i<m;i++)p[i]=s[i]; for(u32 i=m;i<k;i++)p[i]=0x20; }
/* third batch: a search for the first 0 and a load from a constant table at a long index */
static const u8 band[4096]={[0 ... 2047]=3,[2048 ... 4095]=9};
u32 cc2lean_both(const u8*s,u8*t,u32 x){u32 i=0;while(s[i])i++;for(u32 k=0;k<i;k++)t[k]=7;return band[x&4095];}
u32 cc2lean_only(u32 x){return band[x&4095];}
