'use strict';
(()=>{
 const $=id=>document.getElementById(id), all=(sel,root=document)=>[...root.querySelectorAll(sel)];
 const {meta,demos,names,menu}=JSON.parse($('packed').textContent);
 const pages=meta.map(x=>$('p-'+x.key)), title=document.title;
 const notify=text=>{const m=$('message');m.textContent=text;m.hidden=false;clearTimeout(notify.id);notify.id=setTimeout(()=>m.hidden=true,3400)};
 let current=0,zoom=1,variant=0,focusArt=0,editing=null,previous='',dirty=false,notePage=0,picScale=1;
 const clip=n=>Math.max(0,Math.min(pages.length-1,n));
 const currentNote=n=>pages[n].querySelector('.page-note');
 function track(){
  let top=innerHeight*.265,i=0;
  for(let j=0;j<pages.length;j++){if(pages[j].getBoundingClientRect().top>top)break;i=j}
  if(scrollY+innerHeight>=document.documentElement.scrollHeight-2)i=pages.length-1;
  current=i;
  if(document.activeElement!==$('goPage'))$('goPage').value=i+1;
  $('lastpage').disabled=(i===0);
  $('nextpage').disabled=(i===pages.length-1);
  $('progress').style.width=((i+1)/pages.length*100)+'%';
  $('notes').textContent=currentNote(i)?.textContent?'笔记 ✓':'笔记';
  $('notes').title='第 '+(i+1)+' 页的笔记';
 }
 let inflight=false;
 function delayedTrack(){if(!inflight){inflight=true;requestAnimationFrame(()=>{inflight=false;track()})}}
 function go(index,hash=true){
   let n=clip(index);if(!pages[n])return;
   let id='#'+pages[n].id;
   if(hash&&location.hash!==id){try{history.pushState(null,'',id)}catch{location.hash=id}}
   pages[n].scrollIntoView({block:'start',behavior:'instant'});current=n;track()
 }
 function restore(){let i=pages.findIndex(p=>'#'+p.id===location.hash);if(i>=0)go(i,false);else track()}
 window.addEventListener('scroll',delayedTrack,{passive:true});
 window.addEventListener('resize',delayedTrack);
 window.addEventListener('popstate',restore);
 document.fonts.ready.then(restore);
 $('jump').onsubmit=ev=>{ev.preventDefault();let i=parseInt($('goPage').value,10);$('goPage').blur();if(Number.isFinite(i))go(i-1);else track()};
 $('goPage').onfocus=()=>setTimeout(()=>$('goPage').select(),0);
 $('lastpage').onclick=()=>go(current-1);
 $('nextpage').onclick=()=>go(current+1);
 $('zoom').onclick=()=>{
  let n=current;variant=(variant+1)%3;zoom=[1,1.14,1.28][variant];
  document.documentElement.style.setProperty('--zm',zoom);go(n,false);enrichTables();
  notify('正文字号为 '+Math.round(zoom*100)+'%，再次点击可切换。')
 };
 function show(d){
   let el=$(d);
   if(!el.open)el.showModal();el.scrollTop=0
 }
 function closeAll(){all('dialog[open]').forEach(d=>d.close())}
 function find(){
    const raw=$('query').value.trim(),kw=raw.toLowerCase().replace(/\s/g,''),res=$('results');
    res.replaceChildren();
    let last=-1,count=0;
    const num=/^\d+$/.test(kw)&&+kw>=1&&+kw<=100?+kw:0;
    meta.forEach((m,j)=>{
      const page=pages[j],txt=(page.querySelector('article')||page).textContent.replace(/\s/g,'');
      const index=txt.toLowerCase().indexOf(kw);
      if(kw&&num&&num!==j+1)return;
      if(kw&&!num&&index<0&&!(menu[m.ch][1].includes(kw)))return;
      if(m.ch!==last){
        let h=document.createElement('p');h.className='chapter';h.textContent=menu[m.ch][0]+'　'+menu[m.ch][1];res.append(h);last=m.ch
      }
      const a=document.createElement('a'),no=document.createElement('span');
      a.href='#p-'+m.key;no.textContent=String(j+1).padStart(2,'0');a.append(no,m.title);
      if(kw&&!num&&index>=0){
        const s=document.createElement('small');
        s.textContent=(index>15?'…':'')+txt.slice(Math.max(0,index-15),index+kw.length+19)+(index+kw.length+19<txt.length?'…':'');
        a.append(s)
      }
      res.append(a);count++
    });
    if(!count)res.textContent='没有找到这一项，可以试试更短的词。'
 }
 $('browse').onclick=()=>{$('query').value='';find();show('find');$('query').focus({preventScroll:true})};
 $('query').oninput=find;
 $('query').onkeydown=ev=>{if(ev.key==='Enter')$('results').querySelector('a')?.click()};
 function openDemo(k){
  if(!Object.hasOwn(demos,k))return;
  const src=new TextDecoder().decode(Uint8Array.from(atob(demos[k]),c=>c.charCodeAt(0)));
  const no=Object.keys(demos).indexOf(k)+1;
  $('dcaption').textContent='实验 '+String(no).padStart(2,'0')+'　'+names[k];
  $('screen').srcdoc=src;
  $('screen').title=names[k];$('library').close();show('demo')
 }
 $('experiments').onclick=()=>show('library');
 $('showlib').onclick=()=>{$('demo').close();show('library')};
 $('demo').addEventListener('close',()=>{if(!$('demo').open)$('screen').removeAttribute('srcdoc')});
 window.addEventListener('message',ev=>{
    if(ev.source===$('screen').contentWindow&&$('demo').open&&Object.hasOwn(demos,ev.data?.go||''))openDemo(ev.data.go)
 });
 function openPic(el){
    const f=el.closest('figure');
    $('picname').textContent=f.querySelector('figcaption b').textContent;
    $('piccaption').textContent=f.querySelector('figcaption').lastChild.textContent;
    $('bigfig').replaceChildren(el.querySelector('svg').cloneNode(true));
    picScale=1;$('bigfig').style.width='100%';show('picture');
    $('picbody').scrollLeft=0;$('picbody').scrollTop=0
 }
 function zoomPic(n){picScale=Math.min(4.0,Math.max(.75,picScale*n));$('bigfig').style.width=picScale*100+'%'}
 $('wide').onclick=()=>zoomPic(1.4);$('narrow').onclick=()=>zoomPic(1/1.4);
 all('.drawing').forEach(t=>{t.setAttribute('role','button');t.addEventListener('keydown',ev=>{if(ev.key==='Enter'||ev.key===' '){ev.preventDefault();openPic(t)}})});
 document.addEventListener('click',ev=>{
   if(ev.target.closest('[data-close]')){ev.target.closest('dialog').close();return}
   let elem=ev.target.closest('[data-demo]');if(elem){openDemo(elem.dataset.demo);return}
   let pic=ev.target.closest('.drawing');if(pic){openPic(pic);return}
   let a=ev.target.closest('a[href^="#p-"]');
   if(a){ev.preventDefault();const n=pages.findIndex(p=>p.id===a.hash.substring(1));if(n>=0){closeAll();go(n)}}
 });
 window.addEventListener('keydown',ev=>{
   if(document.querySelector('dialog[open]')||editing||ev.target.isContentEditable||ev.target.matches('input,textarea'))return;
   if(ev.key==='ArrowLeft')go(current-1);
   if(ev.key==='ArrowRight')go(current+1);
   if(ev.key==='/'&&!ev.ctrlKey&&!ev.metaKey){ev.preventDefault();$('browse').click()}
 });

 const nonemptyNotes=()=>meta.filter((m,n)=>currentNote(n)?.textContent);
 function updateList(){
   $('mylist').replaceChildren();
   for(let m of nonemptyNotes()){
     let a=document.createElement('a'),b=document.createElement('span'),small=document.createElement('small');
     b.textContent='第 '+m.num+' 页';a.href='#p-'+m.key;
     small.textContent=currentNote(m.num-1).textContent.slice(0,64);
     a.append(b,m.title,small);$('mylist').append(a)
   }
 }
 function commitNote(){
   const where=currentNote(notePage);if(!where)return;
   let s=$('draft').value.trim();
   if(where.textContent!==s){dirty=true;where.textContent=s;where.hidden=!s;track()}
 }
 $('notes').onclick=()=>{
   notePage=current;
   if(!currentNote(notePage))notePage=1;
   $('ntitle').textContent='第 '+(notePage+1)+' 页　'+meta[notePage].title;
   $('draft').value=currentNote(notePage)?.textContent||'';
   updateList();show('memo')
 };
 $('putnote').onclick=()=>{commitNote();$('memo').close();notify('笔记已留在这一页。关闭前请用“更多”里的“保存副本”留存。')};
 $('memo').addEventListener('close',commitNote);
 $('more').onclick=()=>{
   $('edit').disabled=current===0||current===2||!!editing;
   $('summary').textContent='我的笔记共 '+nonemptyNotes().length+' 页，已修订 '+all('.leaf.edited').length+' 页。封面和目录保持固定。'+(dirty?'当前有改动尚未保存副本。':'');
   show('settings')
 };
 function download(content,type,name){
    const url=URL.createObjectURL(new Blob([content],{type})),a=document.createElement('a');
    a.download=name;a.href=url;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),60000)
 }
 function endEdit(ok=true){
   if(!editing)return;
   if(!ok){editing.innerHTML=previous;all('.drawing',editing).forEach(t=>t.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();openPic(t)}})}
   else{
    all('[contenteditable]',editing).forEach(t=>{t.removeAttribute('contenteditable');t.removeAttribute('spellcheck')});
    all('.textpart',editing).forEach(t=>t.replaceWith(document.createTextNode(t.textContent)));
    if(editing.innerHTML!==previous){editing.classList.add('edited');dirty=true}
   }
   editing=null;$('editbar').hidden=true;enrichTables()
 }
 $('edit').onclick=()=>{
   if(editing||current===0||current===2)return;
   let p=pages[current];$('settings').close();editing=p;previous=p.innerHTML;
   let sel='article h2,article h3,article p,article .eq,article th,article td,article aside,.task,figcaption';
   let mark=el=>{el.setAttribute('contenteditable','plaintext-only');el.setAttribute('spellcheck','false')};
   for(let el of all(sel,p)){
     if(!el.childElementCount){mark(el);continue}
     for(let t of Array.from(el.childNodes)){
       if(t.nodeType===3&&t.nodeValue.trim()){
         let span=document.createElement('span');span.className='textpart';span.textContent=t.nodeValue;t.replaceWith(span);mark(span)
       }else if(t.nodeType===1&&t.matches('strong,b')&&!t.children.length)mark(t)
     }
   }
   $('editbar').hidden=false;$('editmsg').textContent='第 '+p.dataset.no+' 页。点浅黄色文字修改。'
 };
 $('doneEdit').onclick=()=>{endEdit(true);notify('修改留在当前页面。保存副本后可以下次接着读。')};
 $('cancelEdit').onclick=()=>{endEdit(false);notify('已撤销本次编辑。')};
 $('saveNotes').onclick=()=>{
    commitNote();
    const list=nonemptyNotes();
    if(!list.length){$('mylist').textContent='请先写下要导出的笔记。';return}
    const txt=list.map(m=>'第 '+m.num+' 页　'+m.title+'\r\n'+currentNote(m.num-1).textContent).join('\r\n\r\n');
    download('\ufeff'+title+'　读书笔记\r\n\r\n'+txt,'text/plain;charset=utf-8',title+'（笔记）.txt');
 };
 function saveFile(){
    if($('memo').open)commitNote();
    endEdit(true);closeAll();
    const copy=document.documentElement.cloneNode(true);
    all('.tableoption',copy).forEach(e=>e.remove());all('.stacked',copy).forEach(e=>e.classList.remove('stacked'));
    for(let id of ['results','query','bigfig','piccaption','mylist','draft','summary'])copy.querySelector('#'+id).replaceChildren();
    copy.querySelector('#screen').removeAttribute('srcdoc');
    copy.querySelector('#message').hidden=true;copy.querySelector('#message').textContent='';
    copy.querySelector('#goPage').setAttribute('value','1');
    copy.querySelector('#notes').textContent='笔记';
    copy.removeAttribute('style');copy.classList.remove('paper');
    download('<!doctype html>\n'+copy.outerHTML,'text/html;charset=utf-8',title+'（我的副本）.html');
    dirty=false;notify('已生成副本，请保留下载的 HTML 文件。')
 }
 all('.savefile').forEach(b=>b.onclick=saveFile);
 $('exportText').onclick=()=>{
   endEdit(true);
   let out=['# '+title,'正文、图注与笔记。插图和交互演示请看配套阅读版。'];
   for(let j=1;j<pages.length;j++){
     const p=pages[j],m=meta[j];
     out.push('## 第 '+m.num+' 页　'+p.querySelector('h2').textContent);
     for(let t of all('.body > *',p)){
       if(t.matches('.tableoption'))continue;
       if(t.matches('figure'))out.push(t.querySelector('figcaption').innerText);
       else if(t.matches('h3'))out.push('### '+t.innerText);
       else if(t.matches('.tablewrap')){
         let rows=all('tr',t).map(tr=>'| '+all('th,td',tr).map(td=>td.textContent.replaceAll('|','｜')).join(' | ')+' |');
         rows.splice(1,0,'|'+all('th',t).map(()=>'---|').join(''));out.push(rows.join('\n'))
       }else out.push(t.innerText)
     }
     if(currentNote(j).textContent)out.push('我的笔记\n\n'+currentNote(j).textContent);
     out.push(all('.refs a',p).map(a=>'['+a.innerText+']('+a.href+')').join('　'));
   }
   download('\ufeff'+out.filter(Boolean).join('\r\n\r\n'),'text/markdown;charset=utf-8',title+'（文字稿）.md')
 };
 function enrichTables(){
   for(let box of all('.tablewrap')){
     const table=box.querySelector('table');
     let controls=box.previousElementSibling;
     if(!controls||!controls.classList.contains('tableoption')){
        controls=document.createElement('div');controls.className='tableoption';
        controls.innerHTML='<span>宽表可以左右滑动</span><button class="tabletoggle" aria-expanded="false">按行展开</button>';
        box.before(controls)
     }
     let span=controls.firstChild, toggle=controls.querySelector('button');
     if(innerWidth>720)box.classList.remove('stacked');
     const enabled=box.classList.contains('stacked');
     controls.classList.toggle('active',enabled||table.scrollWidth>box.clientWidth+2);
     toggle.setAttribute('aria-expanded',String(enabled));
     toggle.textContent=enabled?'恢复横表':'按行展开';
     span.textContent=enabled?'每组对应原表的一行':'宽表可以左右滑动';
     let head=all('th',table).map(k=>k.textContent);
     for(let tr of all('tbody tr',table)){
       all('td',tr).forEach((td,i)=>td.dataset.col=head[i]);
     }
   }
 }
 document.addEventListener('click',ev=>{
   if(ev.target.closest('.tabletoggle')){
     const panel=ev.target.closest('.tableoption'),box=panel.nextElementSibling;
     box.classList.toggle('stacked');box.scrollLeft=0;enrichTables()
   }
 });
 document.fonts.ready.then(()=>{enrichTables();restore()});window.addEventListener('resize',enrichTables);
 window.addEventListener('beforeprint',()=>document.documentElement.classList.add('paper'));
 window.addEventListener('afterprint',()=>document.documentElement.classList.remove('paper'));
 window.addEventListener('beforeunload',ev=>{if(dirty||editing||($('memo').open&&$('draft').value.trim()!==currentNote(notePage)?.textContent)){ev.preventDefault();ev.returnValue=''}});
 track();
})();
