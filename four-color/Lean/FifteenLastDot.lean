import FifteenDotLimit

/-!
最低点数的两个方向。许可表容纳所有真实坐标边和锚的两种常值，
并要求每种可放一点的位置属于二进制斜率的仿射类。
等式由最高次项的余指数给出。升到更高次数时只需重复一条锚边。
-/

namespace Xinghan.Marked
open Q
variable {n : Nat}

structure Actual (allow : (Points n → Q) → Prop) : Prop where
  affine : ∀ f, allow f → Pay n 1 f
  unit : allow (fun _ => 1)
  next : allow (fun _ => exp .a)
  axes : ∀ u : Powers n, wt u = 1 → allow (nmul u)

def hitsAt (l : Cloud n) (allow : (Points n → Q) → Prop) (j : Nat) :=
  ∃ t : List (Points n → Q), t.length = j ∧ (∀ f ∈ t, allow f) ∧ echo (sense l (readDots t)) = 1

variable {allow : (Points n → Q) → Prop} {l : Cloud n} {j k : Nat} {p : Powers n} {c : Q}

theorem actual_powers (a : Actual allow) (p : Powers n) :
    ∃ t : List (Points n → Q), t.length = wt p ∧ (∀ f ∈ t, allow f) ∧ readDots t = nmul p := by
  suffices ∀ b (p : Powers n), wt p = b → ∃ t : List (Points n → Q),
      t.length = wt p ∧ (∀ f ∈ t, allow f) ∧ readDots t = nmul p from this _ p rfl
  intro b
  induction b with
  | zero =>
    intro v h
    rcases split_powers v with ⟨_,q⟩|⟨u,w,_,e,_⟩
    · exact ⟨[],h.symm,by simp,funext fun x => (q x).symm⟩
    omega
  | succ b ih =>
    intro v h
    rcases split_powers v with ⟨e,_⟩|⟨u,w,e,r,s⟩
    · omega
    obtain ⟨t,y,z,q⟩ := ih w (by omega)
    refine ⟨nmul u::t,by rw [List.length_cons,y,r],?_,?_⟩
    · intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact a.axes _ e
      exact z _ m
    funext x
    rw [readDots,q,s]

theorem actual_cost (a : Actual allow) (h : bounded l k) (w : hitsAt l allow j) :
    k ≤ j ∧ (baseTop l k → k < j) := by
  obtain ⟨t,rfl,u,z⟩ := w
  exact pay_list_lower h t (fun f m => a.affine f (u f m)) z

theorem actual_pad (a : Actual allow) (h : hitsAt l allow k) (e : k ≤ j) :
    hitsAt l allow j := by
  induction e with
  | refl => exact h
  | step _ ih =>
    obtain ⟨t,rfl,u,z⟩ := ih
    refine ⟨(fun _ => 1)::t,rfl,?_,?_⟩
    · intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact a.unit
      exact u _ m
    simpa only [readDots,one_mul] using z

theorem actual_limit (a : Actual allow) (m : leading l k p c) (t : echo c = 1) :
    hitsAt l allow k := by
  obtain ⟨r,b,u,e⟩ := actual_powers a (fillThree p)
  have sz := fill_size _ (m.2.1 _ _ m.2.2.1).1
  have top := m.2.2.2.1
  exact ⟨r,by omega,u,by rw [e,top_read m,t]⟩

theorem actual_next (a : Actual allow) (m : leading l k p c) : hitsAt l allow (k+1) := by
  obtain ⟨r,b,u,e⟩ := actual_powers a (fillThree p)
  have sz := fill_size _ (m.2.1 _ _ m.2.2.1).1
  have top := m.2.2.2.1
  refine ⟨(fun _ => addAnchor c)::r,by rw [List.length_cons]; omega,?_,?_⟩
  · intro f mem
    rcases List.mem_cons.mp mem with rfl|q
    · unfold addAnchor
      split
      · exact a.next
      exact a.unit
    exact u f q
  have h : readDots ((fun _ => addAnchor c)::r) = fun x => addAnchor c * nmul (fillThree p) x := by
    funext x
    rw [readDots,e]
  rw [h,sense_scale,top_read m]
  exact anchor_ok m.2.2.2.2

theorem exact_limit (a : Actual allow) (m : leading l k p c) :
    hitsAt l allow j ↔ k ≤ j ∧ (baseTop l k → k < j) := by
  refine ⟨actual_cost a m.2.1,?_⟩
  rintro ⟨u,w⟩
  by_cases e : k < j
  · exact actual_pad a (actual_next a m) e
  have q : ¬ baseTop l k := fun h => e (w h)
  unfold baseTop at q
  obtain ⟨r,q⟩ := Classical.not_forall.mp q
  obtain ⟨b,q⟩ := Classical.not_forall.mp q
  have v := Classical.byContradiction (fun z => q fun g => False.elim (z g))
  have g := Classical.byContradiction (fun z => q fun _ x => False.elim (z x))
  have nb : ¬ Bit b := fun k => q fun _ _ => k
  have z := mt (echo_null b).mp nb
  have light := (bit_ne (echo_bit b)).mp z
  have live : b ≠ 0 := fun t => nb (.inl t)
  exact actual_pad a (actual_limit a ⟨m.1,m.2.1,v,g,live⟩ light) u

end Xinghan.Marked
