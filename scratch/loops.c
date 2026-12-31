#include <stdint.h>
typedef uint8_t u8; typedef uint32_t u32; typedef uint16_t u16;
/* reviewer's loops */
void cc2lean_gapped(u8*p,u32 n,u32 h){for(u32 i=0;i<n;i++)if(i!=h)p[i]=7;}
void cc2lean_once(u8*p,u32 n){u32 i=0;do p[i++]=7;while(i<n);}
void cc2lean_stopz(u8*p,u32 n){for(u32 i=0;i<n;i++){if(p[i]==0)return;p[i]=7;}}
void cc2lean_spill(u8*p,u8*q,u32 n){(void)q;for(u32 i=0;i<n;i++)p[i]=7;}
void cc2lean_smear(u8*p,u32 n){for(u32 i=1;i<n;i++)p[i]=p[i-1];}
void cc2lean_slide(u8*p,u32 n){for(u32 i=0;i<n;i++)p[i]=p[i+1];}
void cc2lean_endless(u32 n){for(u32 i=0;i<=n;i++)__asm__ volatile("");}
void cc2lean_pairs(u16*p,u32 n){for(u32 i=0;i<n;i++)p[i]=0x0707;}
