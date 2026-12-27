import TwelveRegionTrace

/-!
# 循环次序与两个根路区段的共同见证

从层 0 出发，把读数提升为十倍累计线积分加当前层级。
每步改变一个单位。上穿三层时允许先反复折返。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut reverse_walk)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Color Walk Two Link)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y g h : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

/-- 沿给定方向在指定的整数高度提取两条连续的上升边。 -/
theorem Setup.rising_chain (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (k : Int) (kl : 1 ≤ k) (kh : k ≤ 7)
    {es : List (V × V)} (path : Travel (P.innerStep fs σ i) a b es)
    (r : Int) (lo : 10*r + P.coilLevel σ a ≤ k)
    (hi : k+2 ≤ 10*(r + lineSum (P.debt σ true) es) + P.coilLevel σ b) :
    ∃ p u v w t, es = p ++ (u,v) :: (v,w) :: t ∧
      Travel (P.innerStep fs σ i) a u p ∧ P.innerStep fs σ i u v ∧
      P.innerStep fs σ i v w ∧ Travel (P.innerStep fs σ i) w b t ∧
      P.coilLevel σ u = k ∧ P.coilLevel σ v = k+1 ∧ P.coilLevel σ w = k+2 ∧
      lineSum (P.debt σ true) t = r + lineSum (P.debt σ true) es := by
  suffices work : ∀ n : Nat, es.length ≤ n →
      ∃ p u v w t, es = p ++ (u,v) :: (v,w) :: t ∧
        Travel (P.innerStep fs σ i) a u p ∧ P.innerStep fs σ i u v ∧
        P.innerStep fs σ i v w ∧ Travel (P.innerStep fs σ i) w b t ∧
        P.coilLevel σ u = k ∧ P.coilLevel σ v = k+1 ∧ P.coilLevel σ w = k+2 ∧
        lineSum (P.debt σ true) t = r + lineSum (P.debt σ true) es from
    work _ (Nat.le_refl _)
  intro n
  induction n generalizing a es r with
  | zero =>
    intro len
    cases path with
    | here => simp only [lineSum,List.map_nil,List.sum_nil] at hi; omega
    | next => simp at len
  | succ n ih =>
    intro len
    cases path with
    | here => simp only [lineSum,List.map_nil,List.sum_nil] at hi; omega
    | @next a u b us e1 tail =>
      rw [line_cons] at hi ⊢
      have tick1 := P.inner_tick hs surface go e1
      simp only [List.length_cons] at len
      by_cases H : 10*(r + P.debt σ true a u) + P.coilLevel σ u ≤ k
      · obtain ⟨p,y,z,w,t,eq,tp,ey,ez,tw,ly,lz,lw,val⟩ :=
          ih tail _ H (by omega) (by omega)
        exact ⟨(a,u)::p,y,z,w,t,by rw [eq]; rfl,.next e1 tp,ey,ez,tw,ly,lz,lw,by omega⟩
      have ha := P.level_range σ a
      have hu := P.level_range σ u
      have ku : P.coilLevel σ u = k+1 := by omega
      cases tail with
      | here => simp only [lineSum,List.map_nil,List.sum_nil] at hi; omega
      | @next _ w _ ws e2 rem =>
        rw [line_cons] at hi ⊢
        have tick2 := P.inner_tick hs surface go e2
        have hw := P.level_range σ w
        simp only [List.length_cons] at len
        by_cases D : P.coilLevel σ w = k+2
        · exact ⟨[],a,u,w,ws,rfl,.here _,e1,e2,rem,by omega,ku,D,by omega⟩
        obtain ⟨p,y,z,d,t,eq,tp,ey,ez,tw,ly,lz,lw,val⟩ :=
          ih rem 0 (by omega) (by omega) (by omega)
        exact ⟨(a,u)::(u,w)::p,y,z,d,t,by rw [eq]; rfl,.next e1 (.next e2 tp),
          ey,ez,tw,ly,lz,lw,by omega⟩

theorem Setup.positive_origin (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    ∃ o es, P.coilLevel σ o = 0 ∧ Travel (P.innerStep fs σ i) o o es ∧
      (es.map Prod.fst).Nodup ∧ 0 < lineSum (P.debt σ true) es ∧ 10 ≤ es.length := by
  obtain ⟨a,l,travel,nd,pos,lo,all⟩ := P.nonzero_coil hs surface go nz
  obtain ⟨o,m,c⟩ := all 0
  have := P.level_range σ o
  obtain ⟨p,q,rfl,h,k,_⟩ := travel.split_at m
  refine ⟨o,q ++ p,by omega,k.join h,?_,?_,?_⟩
  · have perm : (p ++ q).Perm (q ++ p) := List.perm_append_comm
    exact (perm.map Prod.fst).nodup_iff.mp nd
  · rw [line_join] at pos ⊢
    omega
  · simp only [List.length_append] at lo ⊢
    omega

theorem Setup.cyclic_blocks (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    ∃ o es u a b y z w, P.coilLevel σ o = 0 ∧ Travel (P.innerStep fs σ i) o o es ∧
      (es.map Prod.fst).Nodup ∧ 0 < lineSum (P.debt σ true) es ∧ 10 ≤ es.length ∧
      P.bothBlocks fs σ i es u a b y z w ∧
      ∃ p q r, es = p ++ (u,a) :: (a,b) :: (q ++ (y,z) :: (z,w) :: r) ∧
        Travel (P.innerStep fs σ i) o u p ∧ Travel (P.innerStep fs σ i) b y q ∧
        Travel (P.innerStep fs σ i) w o r ∧
        lineSum (P.debt σ true) r = lineSum (P.debt σ true) es := by
  obtain ⟨o,es,oz,path,nd,pos,len⟩ := P.positive_origin hs surface go nz
  obtain ⟨p,u,a,b,t,split,tp,eu,eb,tail,l1,l2,l3,v1⟩ :=
    P.rising_chain hs surface go 1 (by decide) (by decide) path 0 (by omega) (by omega)
  obtain ⟨q,y,z,w,r,split',tq,ey,ew,tr,l7,l8,l9,v2⟩ :=
    P.rising_chain hs surface go 7 (by decide) (by decide) tail 0 (by omega) (by omega)
  have order : es = p ++ (u,a) :: (a,b) :: (q ++ (y,z) :: (z,w) :: r) := by rw [split,split']
  refine ⟨o,es,u,a,b,y,z,w,oz,path,nd,pos,len,?_,p,q,r,order,tp,tq,tr,by omega⟩
  have au := P.step_back eu
  have zy := P.step_back ey
  obtain ⟨c2,_,_,bP,uS,pm⟩ := P.start_arms hs surface go eb au (.inl l2) (.inl l3) (.inl l1)
  obtain ⟨c8,_,_,yP,wS,pn⟩ := P.start_arms hs surface go zy ew (.inr l8) (.inr l7) (.inr l9)
  refine ⟨⟨l1,l2,l3,l7,l8,l9⟩,?_,⟨au,eb,zy,ew⟩,⟨c2,c8,pm,pn⟩,
    ⟨bP,yP⟩,⟨uS,wS⟩,P.cut_blocks hs surface go eb ey ew l2 l3 l7 l8 l9⟩
  simp [order]

end Xinghan.Joint
