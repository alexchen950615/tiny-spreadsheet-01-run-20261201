import fs from'node:fs';
const E=process.env,I=E.MAKEFUN_INPUT_DIR||'/input',O=E.MAKEFUN_OUTPUT_DIR||'/output';
const Er=c=>({e:c}),isE=v=>v?.e!==undefined;
const[VE,DE,FE,AE,UE,ME,CE]='VALUE!,DIV/0!,REF!,N/A,NUM!,NAME?,CIRC!'.split(',').map(x=>Er('#'+x));
const fin=x=>isFinite(x)?x:UE;
const NT=/^\s*([+-]?[\d.]+(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
let m,RE;
const N=v=>typeof v=='number'?v:v==null?0:isE(v)?v:typeof v=='boolean'?+v:(m=NT.exec(v))?m[2]?+m[1]/100:+m[1]:VE;
const T=v=>typeof v=='string'?v:v==null?'':isE(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':''+(+v.toPrecision(15));
const B=v=>typeof v=='boolean'?v:isE(v)?v:v==null?false:typeof v=='number'?v!==0:({TRUE:1,FALSE:0})[v.toUpperCase()]??VE;
const R=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const z=(v,o)=>v===null?(R(o)?R(o)>1?false:'':0):v;
const C=(a,b)=>{a=z(a,b);b=z(b,a);const x=R(a),y=R(b);return x!==y?x-y:x===1?(a=a.toLowerCase(),b=b.toLowerCase(),(a>b)-(a<b)):a-b};
const K=/\s*(?:(\d+\.?\d*)|("[^"]*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)|([A-Za-z]\w*)|(<>|[<>]=?|[-+*/^&=%,()]))/g;
const at=s=>[s.charCodeAt(0)-64,+s.replace(/\D/g,'')];
const Q=['=<><=>=','&','+-','*/','^'],P=o=>Q.findIndex(g=>g.includes(o));
function parse(src){
  const ts=[...src.matchAll(K)];let i=0;RE=[];
  const op=v=>ts[i]?.[5]===v;
  const ex=p=>{let a;if(op('-')||op('+'))a=[3,ts[i++][5],ex(5)];else{a=prim();for(;op('%');i++)a=[4,a]}while(P(ts[i]?.[5])>=p)a=[6,ts[i++][5],a,ex(P(ts[i-1][5])+1)];return a};
  const prim=()=>{const t=ts[i++];
    if(t[1])return[0,+t[1]];
    if(t[2])return[0,t[2].slice(1,-1)];
    if(t[3]){const s=t[3].match(/[A-Z]\$?\d+/g),p=at(s[0]),r=at(s[1]||s[0]),q=[p[0],p[1],r[0],r[1]];RE.push(q);return[1,q,s.length<2]}
    if(t[4]){const w=t[4].toUpperCase();
      if(op('(')){i++;const a=[];while(!op(')'))a.push(ex(0)),op(',')&&i++;i++;return[5,w,a]}
      return w==='TRUE'?[0,true]:w==='FALSE'?[0,false]:[2,w]}
    const e=ex(0);i++;return e};
  return ex(0);
}
function workbook(text){
  const cells=[],forms=[];
  for(const line of text.split('\n')){
    if(!line)continue;
    const[ref,s]=line.split('\t'),[c,r]=at(ref),x={c,r,ref};
    if(s[0]==='='){x.ast=parse(s.slice(1));x.refs=RE;x.f=1;forms.push(x)}
    else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
    cells[r*32+c]=x;
  }
  const cyc=f=>{const s=[f],v=new Set();while(s.length){const x=s.pop();if(v.has(x))continue;v.add(x);for(const q of x.refs)for(const g of forms)if(g.c>=q[0]&&g.c<=q[2]&&g.r>=q[1]&&g.r<=q[3]){if(g===f)return 1;s.push(g)}}};
  const circ=new Set(forms.filter(cyc));
  const get=(c,r)=>{const x=cells[r*32+c];if(!x)return null;if(!x.f)return x.v;if(circ.has(x))return CE;x.v=ev(x.ast);x.f=0;return x.v};
  const all=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o};
  const gq=n=>n[0]===1?n[1]:null;
  const nums=a=>{const o=[];for(const n of a){const q=gq(n);if(q){for(const v of all(q)){if(isE(v))return v;typeof v=='number'&&o.push(v)}}else{const v=N(ev(n));if(isE(v))return v;o.push(v)}}return o};
  const look=(v,l,t)=>{let f=-1;for(const k in l){const x=l[k];if(typeof x===typeof v){const o=C(x,v);if(t===0){if(o===0)return+k}else if(o*t<=0)f=+k;else break}}return f};
  const W=v=>isE(v)?v:Math.trunc(v);
  const IW=(a,i)=>W(N(ev(a[i])));
  const ag=(a,f)=>{const x=nums(a);return isE(x)?x:f(x)},S=x=>x.reduce((s,y)=>s+y,0);
  const F={
    SUM:a=>ag(a,x=>fin(S(x))),
    AVERAGE:a=>ag(a,x=>x.length?fin(S(x)/x.length):DE),
    MIN:a=>ag(a,x=>x.length?Math.min(...x):0),
    MAX:a=>ag(a,x=>x.length?Math.max(...x):0),
    COUNT:a=>{let n=0;for(const x of a){const q=gq(x);if(q){n+=all(q).filter(v=>typeof v=='number').length;continue}const v=ev(x);n+=v!=null&&!isE(v)&&!isE(N(v))?1:0}return n},
    IF:a=>{const c=B(ev(a[0]));return isE(c)?c:c?ev(a[1]):a[2]?ev(a[2]):false},
    VLOOKUP:a=>{const v=ev(a[0]);if(isE(v))return v;if(v===null)return AE;const q=gq(a[1]);if(!q)return VE;const col=IW(a,2);if(isE(col))return col;const ap=a[3]?B(ev(a[3])):true;if(isE(ap))return ap;if(col<1)return VE;if(col>q[2]-q[0]+1)return FE;const k=look(v,all([q[0],q[1],q[0],q[3]]),+ap);return k<0?AE:get(q[0]+col-1,q[1]+k)},
    INDEX:a=>{const q=gq(a[0]);if(!q)return VE;let r=IW(a,1),c=a[2]?IW(a,2):1;if(isE(r))return r;if(isE(c))return c;if(!a[2]&&q[1]===q[3]&&q[2]>q[0]){c=r;r=1}if(r<1||c<1)return VE;if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)return FE;return get(q[0]+c-1,q[1]+r-1)},
    MATCH:a=>{const v=ev(a[0]);if(isE(v))return v;if(v===null)return AE;const q=gq(a[1]);if(!q)return VE;let t=a[2]?IW(a,2):1;if(isE(t))return t;t=Math.sign(t);if(q[3]-q[1]&&q[2]-q[0])return AE;const k=look(v,all(q),t);return k<0?AE:k+1},
    CONCAT:a=>{let s='',t;for(const n of a){const q=gq(n);for(const v of q?all(q):[ev(n)]){if(isE(t=T(v)))return t;s+=t}}return s},
    LEFT:a=>side(a,1),RIGHT:a=>side(a,0),
    LEN:a=>{const t=T(ev(a[0]));return isE(t)?t:t.length},
    DATE:a=>{const p=a.map(n=>W(N(ev(n)))),e=p.find(isE);if(e)return e;if(p[0]<1900||p[0]>9999)return UE;const s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;return s<61||s>2958465?UE:s},
    YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2)};
  function side(a,l){const t=T(ev(a[0]));if(isE(t))return t;const n=a[1]?IW(a,1):1;if(isE(n))return n;if(n<0)return VE;return l?t.slice(0,n):n?t.slice(-n):''}
  function part(a,k){let n=N(ev(a[0]));if(isE(n))return n;n=W(n);if(n<61||n>2958465)return UE;const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k]}
  function ev(n){const k=n[0],a=n[1],b=n[2],c=n[3];
    if(k===0)return a;
    if(k===1)return b?get(a[0],a[1]):VE;
    if(k===2)return ME;
    if(k===3){const v=ev(b),x=N(v);return a==='+'?v:isE(x)?x:-x||0}
    if(k===4){const x=N(ev(a));return isE(x)?x:x/100}
    if(k===5)return(F[a]||(()=>ME))(b);
    const x=ev(b),y=ev(c);
    if(a==='&'){const s=T(x);if(isE(s))return s;const t=T(y);return isE(t)?t:s+t}
    if('<>='.includes(a[0])){if(isE(x))return x;if(isE(y))return y;const o=C(x,y);return o?o<0?a<'=':a>='>'||a==='<>' :a.includes('=')}
    const u=N(x);if(isE(u))return u;const v=N(y);if(isE(v))return v;
    if(a==='/')return v===0?DE:fin(u/v);
    if(a==='^'){if(u===0&&v===0)return UE;if(u===0&&v<0)return DE;const p=u**v;return p!==p?UE:fin(p)}
    return fin(a==='+'?u+v:a==='-'?u-v:u*v)}
  const fmt=v=>isE(v)?v.e:typeof v=='string'?'"'+v+'"':typeof v=='boolean'?v?'TRUE':'FALSE':''+(v||0);
  return forms.map(x=>x.ref+'\t'+fmt(get(x.c,x.r))+'\n').join('');
}
for(const id of fs.readdirSync(I))fs.mkdirSync(O+'/'+id,{recursive:true}),fs.writeFileSync(O+'/'+id+'/values.txt',workbook(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')));
