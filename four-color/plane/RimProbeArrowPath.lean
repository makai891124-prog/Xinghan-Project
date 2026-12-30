import RimProbeArrowFilm

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {F H : ℕ → V → Hue} {u v w : ℕ × V} {t m : ℕ}
variable {D : ℕ × V → Prop}

def wake (R : V → V → Prop) (x : V) (S : Finset V)
    (F H : ℕ → V → Hue) (v : ℕ × V) : Prop :=
  ∃ a, activeSlot x S F H (0,a) ∧ Relation.ReflTransGen (slotMove R x S F H) (0,a) v

lemma wake.closed (R : V → V → Prop) (x : V) (S : Finset V) (F H : ℕ → V → Hue) :
    arrowClose R x S F H (wake R x S F H) := by
  rintro u v e ⟨a,t,w⟩
  exact ⟨a,t,w.tail e⟩

lemma wake.first (R : V → V → Prop) (F H : ℕ → V → Hue) (e : a ∈ S.erase x) :
    spliceAt S F H (wake R x S F H) 0 a = H 0 a := by
  by_cases r : F 0 a = H 0 a
  · simp [spliceAt,(Finset.mem_erase.mp e).2,r]
  have w : wake R x S F H (0,a) := ⟨a,⟨Nat.zero_le _,e,r⟩,.refl⟩
  simp [spliceAt,(Finset.mem_erase.mp e).2,w]

lemma wake.last (l : ∀ v, ¬ wake R x S F H (10,v)) (e : a ∈ S.erase x) :
    spliceAt S F H (wake R x S F H) 10 a = F 10 a := by
  simp [spliceAt,(Finset.mem_erase.mp e).2,l]

theorem openFilms.path (d : openFilms R x S p)
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) :
    ∃ a b, activeSlot x S F H (0,a) ∧
      Relation.ReflTransGen (slotMove R x S F H) (0,a) (10,b) := by
  suffices ∃ v, wake R x S F H (10,v) by
    obtain ⟨b,a,t,e⟩ := this
    exact ⟨a,b,t,e⟩
  by_contra! u
  apply d _ (l.splice r (wake.closed R x S F H))
  intro a e
  by_cases m : a ∈ S
  · have k := Finset.mem_erase.mpr ⟨e,m⟩
    exact (wake.last u k).trans ((j a k).trans (wake.first R F H k).symm)
  simp [spliceAt,m]

theorem DiskSum.forced_path (d : DiskSum R x p)
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) :
    ∃ a b, activeSlot x S F H (0,a) ∧
      Relation.ReflTransGen (slotMove R x S F H) (0,a) (10,b) :=
  (d.open_films S).path l r j
end Frontier

end Xinghan.Plane
