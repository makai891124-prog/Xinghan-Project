import FifteenOriginJoin

/-!
任取覆盖全体有向边的时间表，表中无需列出环。双控制要求每条拼接闭路位移为零，并要求从原记录逐步重放每条图上闭路时二倍面积和步数同奇偶。形式化与至多四色的双向转换。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S T : Type} {a : T → Nat → S} {n : T → Nat} {u v : T → Nat → Int}
variable {A : S → S → Prop}

def CoversSpace (A : S → S → Prop) (a : T → Nat → S) (n : T → Nat) :=
  ∀ i j, A i j → ∃ t k, k < n t ∧ a t k=i ∧ a t (k+1)=j

def FitsWalk (a : T → Nat → S) (n : T → Nat) (u : T → Nat → Int)
    (p : Nat → S) (k : Nat) (d : Nat → Int) :=
  ∀ i, i<k → steps a n u (p i) (p (i+1)) (d i)

theorem replay_fit {p : Nat → S} {k : Nat} {d : Nat → Int} {x : S → Int}
    (f : AllFit a n u x) (r : FitsWalk a n u p k d) : Fits p d k x :=
  fun i m => gather.mp f _ _ _ (r i m)

theorem has_trace (cover : CoversSpace A a n) {k : Nat} {h : 0 < k} {p : Fin k → S}
    (m : Allowed A h p) {x : S → Int} (f : AllFit a n u x) :
    FitsWalk a n u (cyclic h p) k (traceOf (cyclic h p) x) := by
  intro i z
  have al : A (cyclic h p i) (cyclic h p (i+1)) := by
    have t : (⟨i%k,Nat.mod_lt _ h⟩ : Fin k) = ⟨i,z⟩ := Fin.ext (Nat.mod_eq_of_lt z)
    rw [cyclic,t]; exact m _
  obtain ⟨t,j,b,l,r⟩ := cover _ _ al
  refine ⟨t,j,b,l,r,?_⟩
  rw [← f t j b,l,r]; rfl

def Tests (A : S → S → Prop) (a : T → Nat → S) (n : T → Nat)
    (u v : T → Nat → Int) :=
  ∀ k, ∀ h : 0 < k, ∀ p : Fin k → S, Allowed A h p →
    ∀ dx dy, FitsWalk a n u (cyclic h p) k dx → FitsWalk a n v (cyclic h p) k dy →
      low (swept k dx dy) = low k

def Dual (A : S → S → Prop) (a : T → Nat → S) (n : T → Nat)
    (u v : T → Nat → Int) :=
  ExactRoutes (steps a n u) ∧ ExactRoutes (steps a n v) ∧ Tests A a n u v

theorem two_controls (c : CoversSpace A a n) :
    Dual A a n u v ↔ ∃ x y, AllFit a n u x ∧ AllFit a n v y ∧ ParityArea A x y := by
  constructor
  · rintro ⟨hu,hv,z⟩
    obtain ⟨x,m⟩ := glue.mpr hu
    obtain ⟨y,q⟩ := glue.mpr hv
    refine ⟨x,y,m,q,?_⟩
    intro k h p w
    rw [← from_time]
    exact z k h p w _ _ (has_trace c w m) (has_trace c w q)
  rintro ⟨x,y,m,q,e⟩
  refine ⟨glue.mp ⟨x,m⟩,glue.mp ⟨y,q⟩,?_⟩
  intro k h p w dx dy f g
  rw [sweep_eq h p (replay_fit m f) (replay_fit q g)]
  exact e k h p w

theorem by_tapes (c : CoversSpace A a n) (g : Loopless A) (r : BothWays A) :
    Four A ↔ ∃ u v, Dual A a n u v := by
  rw [four_iff_area g r]
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨fun t => traceOf (a t) x,fun t => traceOf (a t) y,(two_controls c).mpr ?_⟩
    exact ⟨x,y,fun t => recorded _ _ _,fun t => recorded _ _ _,h⟩
  rintro ⟨u,v,w⟩
  obtain ⟨x,y,_,_,h⟩ := (two_controls c).mp w
  exact ⟨x,y,h⟩

end Xinghan.Marked.Moving
