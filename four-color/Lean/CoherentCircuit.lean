import CoherentCollar

/-!
# 同一组 AD 对边上的闭走

有向边首尾相接，允许在任意点回头。若每条闭走的积分为零，
在每个连通分量中按同一个根取路径积分，就得到一份顶点势。
反过来，两个受阻起点的净量不同，便可在同一组对边上测到非零环流。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)

variable {V : Type} {R : V → V → Prop} {W : V → V → Int}
  {a b d : V} {es ts : List (V × V)}

inductive Travel (R : V → V → Prop) : V → V → List (V × V) → Prop where
  | here (a : V) : Travel R a a []
  | next {a b d : V} {es : List (V × V)} : R a b → Travel R b d es → Travel R a d ((a,b) :: es)

def lineSum (W : V → V → Int) (es : List (V × V)) : Int :=
  (es.map (fun e => W e.1 e.2)).sum

theorem line_cons (W : V → V → Int) (a b : V) (es : List (V × V)) :
    lineSum W ((a,b) :: es) = W a b + lineSum W es := by
  simp [lineSum]

theorem line_join (W : V → V → Int) (es ts : List (V × V)) :
    lineSum W (es ++ ts) = lineSum W es + lineSum W ts := by simp [lineSum]

theorem Travel.join (h : Travel R a b es) (k : Travel R b d ts) :
    Travel R a d (es ++ ts) := by
  induction h with
  | here => exact k
  | next e _ ih => exact .next e (ih k)

theorem Travel.reverse (h : Travel R a b es) (symm : ∀ u z, R u z → R z u)
    (skew : ∀ u z, W u z = -W z u) :
    ∃ ts, Travel R b a ts ∧ lineSum W ts = -lineSum W es := by
  induction h with
  | here => exact ⟨[],.here _,by simp [lineSum]⟩
  | @next u z v p edge _ ih =>
    obtain ⟨t,k,eq⟩ := ih
    refine ⟨_,k.join (.next (symm _ _ edge) (.here _)),?_⟩
    rw [line_join,eq,line_cons,line_cons,skew z u]
    change -lineSum W p + (-W u z + 0) = _
    omega

theorem Travel.telescopes (h : Travel R a b es) {ψ : V → Int}
    (eq : ∀ u z, R u z → W u z = ψ z - ψ u) :
    lineSum W es = ψ b - ψ a := by
  induction h with
  | here => simp [lineSum]
  | next e _ ih =>
    rw [line_cons,eq _ _ e,ih]
    omega

def canTravel (R : V → V → Prop) (a b : V) := ∃ es, Travel R a b es

theorem equal_reach (symm : ∀ u z, R u z → R z u) (edge : R a b) :
    canTravel R a = canTravel R b := by
  funext d
  apply propext
  exact ⟨fun ⟨_,w⟩ => ⟨_,.next (symm _ _ edge) w⟩,fun ⟨_,w⟩ => ⟨_,.next edge w⟩⟩

/-- 在每个非空顶点集合上选一次，确保同一连通分量选到同一个根。 -/
noncomputable def selectRoot (S : V → Prop) (h : ∃ a, S a) : V := choose h

noncomputable def baseOf (R : V → V → Prop) (v : V) :=
  selectRoot (canTravel R v) ⟨v,[],.here v⟩

theorem base_same (symm : ∀ u z, R u z → R z u) (edge : R a b) :
    baseOf R a = baseOf R b := by
  have stable {s t : V → Prop} (eq : s = t) (hs : ∃ i, s i) (ht : ∃ i, t i) :
      selectRoot s hs = selectRoot t ht := by cases eq; rfl
  exact stable (equal_reach symm edge) _ _

theorem to_base (R : V → V → Prop) (v : V) : canTravel R v (baseOf R v) :=
  choose_spec (show ∃ a, canTravel R v a from ⟨v,[],.here v⟩)

/-- 适用于不连通、允许孤立点的任意对称关系，不要求先给顶点排序。 -/
theorem potential_iff (symm : ∀ u z, R u z → R z u)
    (skew : ∀ u z, W u z = -W z u) :
    Integrates R W ↔ ∀ v p, Travel R v v p → lineSum W p = 0 := by
  constructor
  · rintro ⟨ψ,eq⟩ _ _ h
    rw [h.telescopes eq,Int.sub_self]
  · intro zero
    let route := fun u => choose (to_base R u)
    have root (u) : Travel R u (baseOf R u) (route u) := choose_spec (to_base R u)
    refine ⟨fun u => -lineSum W (route u),fun u z edge => ?_⟩
    obtain ⟨p,w,eq⟩ := (root u).reverse symm skew
    rw [base_same symm edge] at w
    have h := zero _ _ (.next edge ((root z).join w))
    rw [line_cons,line_join,eq] at h
    dsimp only
    omega

variable {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {σ τ : Bits G v x l c}
  {i : K G v x l c} {fs : List (Ten.Face V)}

theorem Setup.delta_skew (P : Setup G v x l f c) (σ τ : Bits G v x l c) (u z : V) :
    P.weight σ u z - P.weight τ u z = -(P.weight σ z u - P.weight τ z u) := by
  rw [P.weight_skew σ u z,P.weight_skew τ u z]
  omega

theorem Setup.net_circuit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (ne : P.net fs σ i ≠ P.net fs τ i) :
    ∃ a es, Travel (P.collar i) a a es ∧
      lineSum (fun b d => P.weight σ b d - P.weight τ b d) es ≠ 0 := by
  apply byContradiction
  intro no
  apply ne
  apply P.net_integrates hs ht surface
  apply (potential_iff (fun _ _ => P.collar_symm) (P.delta_skew σ τ)).mpr
  exact fun a es h => byContradiction fun nz => no ⟨a,es,h,nz⟩


/-- 对一条闭走，只取每条边的起点，避免把终点再数一次。 -/
theorem Travel.split_at (h : Travel R a b es) (m : d ∈ es.map Prod.fst) :
    ∃ p q, es = p ++ q ∧ Travel R a d p ∧ Travel R d b q ∧ 0 < q.length := by
  induction h with
  | here => contradiction
  | @next u z w t e k ih =>
    rw [List.map_cons,List.mem_cons] at m
    rcases m with eq|m
    · change d = u at eq
      subst d
      exact ⟨[],_,rfl,.here _,.next e k,by simp⟩
    obtain ⟨p,q,eq,s,r,n⟩ := ih m
    exact ⟨_,q,by rw [eq]; rfl,.next e s,r,n⟩

theorem Travel.split_repeat (h : Travel R a b es) (dup : ¬ (es.map Prod.fst).Nodup) :
    ∃ u p q r, es = p ++ q ++ r ∧ Travel R a u p ∧ Travel R u u q ∧
      Travel R u b r ∧ 0 < q.length ∧ 0 < r.length := by
  induction h with
  | here => exact (dup .nil).elim
  | @next u z w t e k ih =>
    rw [List.map_cons,List.nodup_cons] at dup
    by_cases m : u ∈ t.map Prod.fst
    · obtain ⟨p,q,eq,s,r,n⟩ := k.split_at m
      exact ⟨u,[],(u,z) :: p,q,by rw [eq]; rfl,.here _,.next e s,r,by simp,n⟩
    obtain ⟨a,p,q,r,eq,s,y,l,u1,u2⟩ := ih (fun nd => dup ⟨m,nd⟩)
    exact ⟨a,(u,z) :: p,q,r,by rw [eq]; rfl,.next e s,y,l,u1,u2⟩

/-- 一个正积分的闭走中总有一个正积分的简单圈。 -/
theorem Travel.positive_simple {a : V} {es : List (V × V)} (h : Travel R a a es) (pos : 0 < lineSum W es) :
    ∃ b ts, Travel R b b ts ∧ (ts.map Prod.fst).Nodup ∧ 0 < lineSum W ts := by
  by_cases nd : (es.map Prod.fst).Nodup
  · exact ⟨_,_,h,nd,pos⟩
  obtain ⟨u,p,q,r,eq,s,y,l,n,m⟩ := h.split_repeat nd
  have sizes : es.length = p.length + q.length + r.length := by
    rw [eq,List.length_append,List.length_append]
  rw [eq,line_join,line_join] at pos
  by_cases hot : 0 < lineSum W q
  · exact Travel.positive_simple y hot
  · exact Travel.positive_simple (s.join l) (by rw [line_join]; omega)
termination_by es.length
decreasing_by all_goals simp_all only [List.length_append] <;> omega

theorem Setup.line_mod (P : Setup G v x l f c) (σ : Bits G v x l c)
    (h : Travel R a b es) :
    (lineSum (P.weight σ) es -
      (TenLocal.norm (Ten.height (Ten.stamp (P.history σ b)) - 0) -
        TenLocal.norm (Ten.height (Ten.stamp (P.history σ a)) - 0))) % 5 = 0 := by
  induction h with
  | here => simp [lineSum]
  | @next u z w t e k ih =>
    have step := quantized (Ten.stamp (P.history σ u)) (Ten.stamp (P.history σ z)) 0
    rw [line_cons]
    unfold Setup.weight at *
    dsimp only at step
    omega

theorem line_difference (es : List (V × V)) (W U : V → V → Int) :
    lineSum (fun b d => W b d - U b d) es = lineSum W es - lineSum U es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    rw [line_cons,line_cons,line_cons,ih]
    omega

/-- 取正方向并去掉重复顶点。两份轨迹在同一简单圈上的积分相差正的五倍数。 -/
theorem Setup.net_simple (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (ne : P.net fs σ i ≠ P.net fs τ i) :
    ∃ a es, Travel (P.collar i) a a es ∧ (es.map Prod.fst).Nodup ∧
      ∃ k : Int, 0 < k ∧ lineSum (P.weight σ) es - lineSum (P.weight τ) es = 5 * k := by
  let W := fun b d => P.weight σ b d - P.weight τ b d
  obtain ⟨a,es,h,nz⟩ := P.net_circuit hs ht surface ne
  have hot : ∃ b ts, Travel (P.collar i) b b ts ∧ 0 < lineSum W ts := by
    by_cases pos : 0 < lineSum W es
    · exact ⟨_,_,h,pos⟩
    · obtain ⟨ts,r,eq⟩ := h.reverse (fun _ _ => P.collar_symm) (P.delta_skew σ τ)
      change lineSum W ts = -lineSum W es at eq
      change lineSum W es ≠ 0 at nz
      exact ⟨_,_,r,by omega⟩
  obtain ⟨_,_,t,k⟩ := hot
  obtain ⟨b,ts,r,nd,pos⟩ := t.positive_simple k
  unfold W at pos
  rw [line_difference] at pos
  have m := P.line_mod σ r
  have n := P.line_mod τ r
  refine ⟨b,ts,r,nd,(lineSum (P.weight σ) ts - lineSum (P.weight τ) ts) / 5,?_⟩
  omega

end Xinghan.Joint
