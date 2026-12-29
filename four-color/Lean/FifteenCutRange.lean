import FifteenCutWitness

/-!
每列点数给定时，前缀点数减去列数就是相对高度。起点允许从零、一、二中选。所有高度之差至多二等价于能把全体高度平移进这个窗口。
-/
namespace Xinghan.Marked.Cut

open Wheel

def bill (s : Strip) := s.map (fun a => a.1+a.2)
def height (p : List Nat) := (p.sum : Int)-p.length

theorem bill_shift (s : Strip) : height (bill s)=shift s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨d,r⟩ := a
    have z := shift_join [(d,r)] s
    rw [one_charge,List.singleton_append] at z
    rw [z,← ih]
    change height ((d+r)::bill s)=_
    simp [height];omega

theorem height_plus (p q : List Nat) : height (p++q)=height p+height q := by
  simp [height];omega

def lower (p : List Nat) (i : Nat) :=
  ∀ u v, p=u++v → 0≤(i:Int)+height u ∧ (i:Int)+height u≤2

def narrow (p : List Nat) :=
  ∀ u v x y, p=u++v → p=x++y → height u-height x≤2

theorem empty_level (p : List Nat) {i : Nat} (h : lower p i) : i≤2 := by
  have k := (h [] p rfl).2
  rw [show height []=0 by rfl] at k
  omega

theorem width (p : List Nat) : narrow p ↔ ∃ i, lower p i := by
  constructor
  · intro h
    have z : height []=0 := rfl
    have b (u v) (a : p=u++v) := h u v [] p a rfl
    have c (u v) (a : p=u++v) := h [] p u v rfl a
    by_cases e : ∀ u v, p=u++v → 0≤height u
    · refine ⟨0,?_⟩
      intro u v l
      have k := e u v l
      have t := b u v l
      omega
    by_cases f : ∀ u v, p=u++v → -1≤height u
    · refine ⟨1,?_⟩
      intro u v l
      have k := f u v l
      refine ⟨by omega,?_⟩
      apply Classical.byContradiction
      intro m
      apply e
      intro a g w
      have t := h u v a g l w
      omega
    refine ⟨2,?_⟩
    intro u v l
    have k := c u v l
    refine ⟨by omega,?_⟩
    apply Classical.byContradiction
    intro m
    apply f
    intro a g w
    have t := h u v a g l w
    omega
  rintro ⟨i,a⟩ u v x y e f
  have b := a _ _ e
  have c := a _ _ f
  omega

theorem first {p : Nat} {s : List Nat} {i : Nat} (a : lower (p::s) i) :
    1≤i+p ∧ i+p≤3 ∧ lower s (i+p-1) := by
  have b := a [p] s rfl
  have c : height [p]=(p:Int)-1 := by simp [height]
  refine ⟨by omega,by omega,?_⟩
  intro u v e
  have k := a ([p]++u) v (by simp [e])
  rw [height_plus,c] at k
  omega

theorem necessary {s : Strip} {i j} (h : i≤2) (q : flow s i=some j) : lower (bill s) i := by
  intro u v e
  obtain ⟨l,t,b,rfl,_⟩ := List.map_eq_append_iff.mp e
  rw [b,flow_join] at q
  cases a : flow l i with
  | none => simp [a] at q
  | some w =>
    have z := within h a
    change 0≤(i:Int)+height (bill l) ∧ (i:Int)+height (bill l)≤2
    rw [bill_shift,displacement a]
    omega

end Xinghan.Marked.Cut
