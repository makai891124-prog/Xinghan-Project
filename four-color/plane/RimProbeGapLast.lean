import RimProbeQuartetTotal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

open Relation
variable {F H : ℕ → V → Hue} {i j : ℕ} {u : ℕ × V}

def vacantInk (d e g : Hue) := Cuts.diff (Cuts.diff d e) g

lemma vacantInk.complete {d e g : Hue} (l : d ≠ e) (r : d ≠ g) (k : e ≠ g) :
    FourNames d e g (vacantInk d e g) := by
  have w := (by decide : ∀ d e g : Hue, d ≠ e → d ≠ g → e ≠ g →
    d ≠ vacantInk d e g ∧ e ≠ vacantInk d e g ∧ g ≠ vacantInk d e g) d e g l r k
  exact ⟨l,r,w.1,k,w.2.1,w.2.2⟩

def slid (F H : ℕ → V → Hue) (i : ℕ) : V → Hue :=
  if i = 10 then H 1 else F (i+1)

lemma Film.slid_time (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) (k : a ∈ S.erase x) (u : i < 10) :
    tonePair (slid F H i a) (slid F H (i+1) a) := by
  have e := (Finset.mem_erase.mp k).1
  simp only [slid,ite_eq_right (ne_of_lt u)]
  split_ifs with m
  · rw [m,j _ k]
    exact r.time 0 (by decide) _ e
  exact l.time _ (by omega) _ e
end Frontier

end Xinghan.Plane
