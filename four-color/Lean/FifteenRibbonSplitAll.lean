import FifteenRibbonMinimum

/-!
将每条边是不是指数零分成两种选择。先在一般的函数上证明每个输入仅落入一项，整步推理只用有限表递推。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

/-- Add a function of a subset over all two-way choices in a fixed edge order. -/
def addOver : List E → (List E → Q) → Q
  | [], f => f []
  | x::s,f => addOver s f + addOver s (fun M => f (x::M))

def Tells (s : List E) (b : E → P) (M : List E) :=
  ∀ x ∈ s, x∈M ↔ b x=.z

omit [DecidableEq E] in
theorem vanish {f : List E → Q} (j : ∀ M, M⊆s → f M=0) : addOver s f=0 := by
  induction s generalizing f with
  | nil => exact j [] (by simp)
  | cons x s ih =>
    rw [addOver,ih (fun M a => j M (fun _ t => List.mem_cons_of_mem _ (a t))),
       ih (f:=fun T => f (x::T)) (fun M a => j _ (List.cons_subset_cons _ a)),add0]

omit [DecidableEq E] in
theorem none_here (i : x∉s) (j : M⊆s) (t : b x≠.z) :
    Tells (x::s) b M ↔ Tells s b M := by
  have k : x∉M := fun r => i (j r)
  simp [Tells,k,t]

omit [DecidableEq E] in
theorem has_here (i : x∉s) (t : b x=.z) :
    Tells (x::s) b (x::M) ↔ Tells s b M := by
  have k (y : E) (a : y∈s) : y≠x := fun e => i (e ▸ a)
  constructor
  · intro z y a
    simpa only [List.mem_cons,k _ a,false_or] using z y (List.mem_cons_of_mem _ a)
  intro z y a
  rcases List.mem_cons.mp a with rfl|u
  · exact iff_of_true List.mem_cons_self t
  simp only [List.mem_cons,k _ u,false_or,z y u]

omit [DecidableEq E] in
theorem lookup (b : E → P) (a : s.Nodup) (v : Q) (f : List E → Q)
    (j : ∀ M, M⊆s → Tells s b M → f M=v)
    (k : ∀ M, M⊆s → ¬Tells s b M → f M=0) : addOver s f=v := by
  induction s generalizing f with
  | nil => exact j [] (by simp) (by simp [Tells])
  | cons x s ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp a
    have simple (M : List E) (t : M⊆s) : M⊆x::s :=
      fun _ m => List.mem_cons_of_mem _ (t m)
    rw [addOver]
    by_cases h : b x=.z
    · rw [vanish (f:=f) (s:=s) (fun M t => k M (simple _ t)
            (fun z => p (t ((z x List.mem_cons_self).mpr h)))),zero_add]
      apply ih q
      · exact fun M t z => j _ (List.cons_subset_cons _ t) ((has_here p h).mpr z)
      exact fun M t z => k _ (List.cons_subset_cons _ t) (mt (has_here p h).mp z)
    rw [vanish (f:=fun M => f (x::M)) (s:=s) (fun M t => k _ (List.cons_subset_cons _ t)
          (fun z => h ((z x List.mem_cons_self).mp List.mem_cons_self))),add0]
    apply ih q
    · exact fun M t z => j _ (simple M t) ((none_here p t h).mpr z)
    exact fun M t z => k _ (simple M t) (mt (none_here p t h).mp z)

end Xinghan.Marked.Ribbon
