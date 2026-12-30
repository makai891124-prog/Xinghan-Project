import RimProbeGapTravel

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

theorem openFilms.inside (d : openFilms R x S p) (e : touchesTriangle R x S)
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) :
    ∃ i, 0 < i ∧ i < 10 ∧ passesEdge R x F H i := by
  by_contra! t
  obtain ⟨a₀,b₀,w,u⟩ := d.path l r j
  obtain ⟨a,m,v⟩ := walk_gap t w.2.1 u
  have p : ReflTransGen (stayPut R x S F H a) 0 10 :=
    v.elim (fun q => q.2) id
  obtain ⟨b,c,ab,ac,bc⟩ := e a m
  have h := t 1 (by decide) (by decide)
  have g := ((verticalStep.criterion (l.time 1 (by decide) a ab.1)).mpr
    (stayPut.cut p (by decide))).apart
  obtain ⟨o,o₁⟩ := passesEdge.room h ab
  obtain ⟨k,k₁⟩ := passesEdge.room h ac
  obtain ⟨x₁,y₁⟩ := passesEdge.room h bc
  have v : FourNames (F 1 a) (F 1 b) (F 1 c) (H 1 a) :=
    ⟨l.proper 1 (by decide) _ _ ab,l.proper 1 (by decide) _ _ ac,g,
      l.proper 1 (by decide) _ _ bc,o.symm,k.symm⟩
  have m : FourNames (F 1 a) (F 1 c) (F 1 b) (H 1 a) :=
    ⟨v.mu,v.mn,v.mv,v.nu.symm,v.uv,v.nv⟩
  apply l.gap r j ab ac bc (fun _ q => stayPut.cut p q) _
    (fourth_unchanged v o₁ x₁ (r.proper 1 (by decide) _ _ ab).symm).symm
    (fourth_unchanged m k₁ y₁ (r.proper 1 (by decide) _ _ ac).symm).symm
  exact fun i b q => ⟨(passesEdge.room (t i b q) ab).1,(passesEdge.room (t i b q) ac).1⟩

theorem DiskSum.inside (d : DiskSum R x p) (e : touchesTriangle R x S)
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) :
    ∃ i, 0 < i ∧ i < 10 ∧ passesEdge R x F H i :=
  (d.open_films _).inside e l r j
end Frontier

end Xinghan.Plane
