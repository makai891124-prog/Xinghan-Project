import RimProbeQuartetWalk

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

def touchesTriangle (R : V → V → Prop) (x : V) (S : Finset V) :=
  ∀ a ∈ S.erase x, ∃ b c, omitAt R x a b ∧ omitAt R x a c ∧ omitAt R x b c

theorem openFilms.passes (d : openFilms R x S p) (e : touchesTriangle R x S)
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) :
    ∃ i < 10, passesEdge R x F H i := by
  by_contra! t
  obtain ⟨a,b,w,u⟩ := d.path l r j
  have p : ReflTransGen (stayPut R x S F H a) 0 10 :=
    (walk_passes t u).elim (fun q => q.2) id
  obtain ⟨b,c,ab,ac,bc⟩ := e a w.2.1
  have h := t 0 (by decide)
  obtain ⟨o,o₁⟩ := passesEdge.room h ab
  obtain ⟨k,k₁⟩ := passesEdge.room h ac
  obtain ⟨x₁,y₁⟩ := passesEdge.room h bc
  have v : FourNames (F 0 a) (F 0 b) (F 0 c) (H 0 a) :=
    ⟨l.proper 0 (by decide) _ _ ab,l.proper 0 (by decide) _ _ ac,w.2.2,
      l.proper 0 (by decide) _ _ bc,o.symm,k.symm⟩
  have m : FourNames (F 0 a) (F 0 c) (F 0 b) (H 0 a) :=
    ⟨v.mu,v.mn,v.mv,v.nu.symm,v.uv,v.nv⟩
  apply l.quartet r j ab ac bc (fun _ q => stayPut.cut p q) _
    (fourth_unchanged v o₁ x₁ (r.proper 0 (by decide) _ _ ab).symm).symm
    (fourth_unchanged m k₁ y₁ (r.proper 0 (by decide) _ _ ac).symm).symm
  exact fun i q => ⟨(passesEdge.room (t i q) ab).1,(passesEdge.room (t i q) ac).1⟩

theorem DiskSum.passes (d : DiskSum R x p) (e : touchesTriangle R x S)
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a) :
    ∃ i < 10, passesEdge R x F H i :=
  (d.open_films _).passes e l r j
end Frontier

end Xinghan.Plane
