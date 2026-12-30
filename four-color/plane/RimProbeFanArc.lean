import RimProbeRoots

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

/-- A simple circular boundary with a common adjacent vertex on the other side. -/
structure ApexRim (R : V → V → Prop) (x : V) (u : Fin n → V) : Prop where
  inj : Injective u
  spoke : ∀ i, R x (u i)
  step : ∀ {i j : Fin n}, i.val + 1 = j.val → R (u i) (u j)
  close : ∀ {i j : Fin n}, i.val + 1 = n → j.val = 0 → R (u i) (u j)

def fourRuns (a b c d i : Fin n) : Fin n :=
  if i < b then a else if i < c then b else if i < d then c else d

lemma four_idem (e : a < b) (g : b < c) (k : c < d) (i : Fin n) :
    fourRuns a b c d (fourRuns a b c d i) = fourRuns a b c d i := by
  unfold fourRuns
  split_ifs <;> omega

lemma four_in (h : fourRuns a b c d i = fourRuns a b c d j)
    (s : i ≤ k) (t : k ≤ j) (e : a < b) (g : b < c) (l : c < d) :
    fourRuns a b c d i = fourRuns a b c d k := by
  unfold fourRuns at *
  split_ifs at * <;> omega

def onRimMap (u : Fin n → V) (r : Fin n → Fin n) (v : V) :=
  if h : ∃ i, u i = v then u (r (Classical.choose h)) else v

lemma onRim_eq {r : Fin n → Fin n} (h : Injective u) (i : Fin n) :
    onRimMap u r (u i) = u (r i) := by
  have k : ∃ j, u j = u i := ⟨i,rfl⟩
  rw [onRimMap,dite_eq_left k,h (Classical.choose_spec k)]

lemma offRim_eq {r : Fin n → Fin n} (g : ∀ i, u i ≠ x) :
    onRimMap u r x = x := by
  exact dite_eq_right (fun p => by obtain ⟨i,e⟩ := p;exact g i e)

lemma along_indices {A : V → V → Prop} (h : i ≤ j)
    (p : ∀ k l : Fin n, i ≤ k → l ≤ j → k.val + 1 = l.val → A (u k) (u l)) :
    connect A (u i) (u j) := by
  suffices ∀ r : ℕ, ∀ m : Fin n, i.val + r = m.val → m ≤ j → connect A (u i) (u m) from
    this (j.val - i.val) j (by omega) le_rfl
  intro r
  induction r with
  | zero =>
    intro m e _
    have q : i = m := by omega
    exact q ▸ connect_refl _
  | succ r ih =>
    intro m e w
    let k : Fin n := ⟨i.val+r,by omega⟩
    have a : k.val = i.val+r := rfl
    exact connect_trans (ih k rfl (by omega)) (connect_of_rel (p k m (by omega) w (by omega)))

end Frontier

end Xinghan.Plane
