// Rebuild both self-contained mathematical blueprints with Node, KaTeX and Graphviz.
const fs = require("node:fs"), path = require("node:path"), cp = require("node:child_process");
const root=path.resolve(__dirname,'..'), read=n=>fs.readFileSync(n,'utf8');
const katex=require('katex'), dist=path.dirname(require.resolve('katex'));
function render(second){
const output=path.join(root,'docs','blueprint',second?'Aqlambda':'');
const file=n=>path.join(output,n);
const result=second?'Theorem 1.3':'Theorem 1.1';
const source=read(file('Blueprint.md')).replace(/\r/g,'');
const states=JSON.parse(read(file('verification.json')));
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const tex=(formula,displayMode)=>katex.renderToString(formula,{
  displayMode,throwOnError:true,strict:'error'
});
const math=s=>s.split(/(\$[^$\n]*?\$)/g).map((t,i)=>{
  if(!(i%2))return esc(t).replace(/\*\*(.*?)\*\*/g,"<strong>$1</strong>");
  return tex(t.slice(1,-1).replace(/^`|`$/g,''),false);
}).join('');
const prose=s=>s.trim().split(/\n\n+/).map(p=>{
  const block=p.match(/^```math\n([\s\S]+)\n```$/);
  if(block)return tex(block[1],true);
  if(/```/.test(p))throw Error("Unrecognized math block: "+p.slice(0,100));
  return '<p>'+math(p)+'</p>';
}).join('\n');
const [intro,...items]=source.split(/^## /m);
const entries=items.map(i=>{
  let a=i.match(/^(\w+) · (.*?)\n<!-- (.*?) \| *(.*?) *\| (\w+) -->\n+([\s\S]*)$/);
  if(!a)throw Error(i.slice(0,110));
  const [,id,title,pages,d,kind,body]=a;
  const deps=d.split(' ').filter(Boolean), st=states[id]||{};
  return {id,title,pages,deps,body,kind,state:st.state||kind,details:st.details,links:st.links||[]};
});
const nodes=Object.fromEntries(entries.map(a=>[a.id,a]));
const label=second?Object.fromEntries(Object.entries(states).map(([id,v])=>[id,v.label])):
{A:"Setting",T:"Theorem 1.1",N:"Invariant forms",B:"Root changes",C:"Lemma 2.2",D:"Lemma 2.1",E:"Lemmas 3.2–3.3",F:"Lemma 3.4",G:"Proposition 3.1",I:"Lemma 4.1",J:"Proposition 4.2",R:"Corollary 4.3",K:"§5 · Opposition",P:"§6 · Polynomial",M:"Lemma 6.3",S:"§7 · Poles",Y:"Lemma 7.4",O:"§8 · Adjoining",V:"§15 · One endpoint",U:"§9 · Endpoints",Z:"§10 · Deletion",W:"§§11–12 · Ties",H:"§13 · Minimality",B2:"§14 · Mixed form",B3:"§17 · Reinsertion",B4:"§18 · Comparison",L:"Theorem 18.1",X1:"Compact theory",X2:"Oscillator",X3:"Intertwiners",X4:"Matrix theory"};
const colors={definitions:'#d6e9f8',external:'#e9e6f6',standard:'#d6e9f8',internal:'#fbf1d9',target:'#f9debd',checked:'#c5eadb',partial:'#fff0c6',conditional:'#f7d4d9'};
const names={definitions:'Definitions',external:'External result',standard:'Classical prerequisite',internal:'Proof required',target:'Main assertion',checked:'Proved in Lean',partial:'Partly proved in Lean',conditional:'Conditional proof in Lean'};
const reach=(id,trail=[])=>{
  if(!nodes[id]||trail.includes(id)) throw Error('Invalid dependency '+trail.concat(id).join(' → '));
  return new Set(nodes[id].deps.flatMap(d=>[d,...reach(d,[...trail,id])]));
};
const all=reach("T");
if(Object.keys(nodes).length!==entries.length)throw Error('Duplicate entry in '+result);
for(const a of entries)if(!label[a.id]||!names[a.state])throw Error('Missing label or state for '+a.id);
for(const a of entries)if(a.id!='T'&&!all.has(a.id))throw Error('Unconnected '+a.id);
for(const id in states)if(!nodes[id])throw Error(id);
const dot=['digraph Upq {','graph [rankdir=TB, bgcolor="transparent", fontname="Arial", pad="0.15", nodesep="0.17", ranksep="0.27", splines=polyline, outputorder=edgesfirst];','node [shape=box, style="rounded,filled", color="#a3b2bb", penwidth=0.75, fontname="Arial", fontsize=12.5, margin="0.12,0.07", height=0.37, fontcolor="#132f41"];','edge [color="#8398a4", penwidth=1, arrowsize=0.6];'];
for(const {id,title,state,deps} of entries){
  const thick=id=='T'||id=='R'||id=='L';
  dot.push(id+' [id="node-'+id+'", label="'+label[id]+'", tooltip="'+title+'", URL="#'+id+'", fillcolor="'+colors[state]+'"'+(thick?', penwidth=1.8, color="#165454", fontname="Arial Bold"':'')+'];');
  for(const d of deps)if(!deps.some(b=>b!=d&&reach(b).has(d)))dot.push(d+' -> '+id+' [id="edge-'+d+'-'+id+'"];');
}
dot.push('}'); fs.writeFileSync(file('dependencies.dot'),dot.join('\n')+'\n');
const svg=cp.execFileSync('dot',['-Tsvg',file('dependencies.dot')],{encoding:'utf8'}).replace(/^[\s\S]*?(?=<svg )/,'');
fs.writeFileSync(file('dependencies.svg'),svg.replace(/xlink:href="#/g,'xlink:href="index.html#'));
const tag=id=>'<a class="chip" href="#'+id+'">'+esc(label[id])+'</a>';
const card=a=>{
  let links=a.links.map(([url,title])=>{
    if(!fs.existsSync(path.resolve(output,url.split('#')[0])))throw Error('Missing '+url);
    return '<a class="lean" href="'+esc(url)+'">'+esc(title)+'</a>';
  }).join('');
  return '<article id="'+a.id+'" tabindex="-1"><div class="meta"><span style="background:'+colors[a.state]+'">'+names[a.state]+'</span> pp. '+a.pages+'</div><h2>'+esc(a.title)+'</h2>'+
    (a.deps.length?'<div class="deps">Uses '+a.deps.map(tag).join(' ')+'</div>':'')+
    prose(a.body)+(a.details?'<div class="proof">'+prose(a.details)+links+'</div>':'')+'</article>';
};
let css=read(path.join(dist,'katex.min.css')).replace(/src:url\((fonts\/[^)]+\.woff2)\)[^;}]+/g,(_,f)=>'src:url(data:font/woff2;base64,'+fs.readFileSync(path.join(dist,f)).toString('base64')+') format("woff2")');
const license=read(path.resolve(dist,'../LICENSE'));
const show=Array.from(new Set(entries.map(a=>a.state))).map(k=>'<span class="key"><i style="background:'+colors[k]+'"></i>'+names[k]+'</span>').join('');
let body=read(path.join(__dirname,'layout.html')).replace('/*katex*/',()=>css).replace('<!--license-->',()=>'<!-- KaTeX\n'+license+'-->')
.replaceAll('<!--result-->',result)
.replace('<!--other-->',second?'<a href="../index.html#T">Theorem 1.1</a>':'<a href="Aqlambda/index.html#T">Theorem 1.3</a>')
.replace('<!--title-->',()=>math(intro.split('\n')[0].slice(2))).replace('<!--intro-->',()=>prose(intro.slice(intro.indexOf('\n'))))
.replace('<!--graph-->',()=>svg).replace('<!--legend-->',()=>show)
.replace('<!--entries-->',()=>entries.map(card).join('\n'))
.replace('/*ancestors*/{}',()=>JSON.stringify(Object.fromEntries(entries.map(a=>[a.id,[...reach(a.id)]]))));
fs.writeFileSync(file('index.html'),body);
console.log(entries.length+" entries, "+dot.filter(l=>l.includes(" -> ")).length+" edges after transitive reduction. All entries lead to "+result+".");
}
render(false);
render(true);
