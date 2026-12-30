import RimProbeBoxNecklace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {D V A F : Type}

variable {g : D → D} {v : D → V}

theorem names_count [Fintype D] [Fintype V]
    (h : Injective g) (s : Surjective v) (t : ∀ i, v (g i) = v i) :
    Fintype.card V ≤ fcard g Set.univ ∧
    (fcard g Set.univ ≤ Fintype.card V → ∀ i j, v i = v j ↔ fconnect g i j) := by
  let L := frel g
  let _ : Fintype (Parts L) := Fintype.ofFinite _
  let p := fun b => v (surjInv (block_surj L) b)
  have c (i j) (a : connect L i j) : v i = v j := by
    induction a with
    | refl => rfl
    | tail _ u ih =>
      rw [←u,t,ih]
  have d (i) : p (block L i) = v i := c _ _
    ((block_eq (fconnect_sym h) _ _).mp (surjInv_eq (block_surj L) _))
  have q : Surjective p := by
    intro a
    obtain ⟨i,rfl⟩ := s a
    exact ⟨_,d i⟩
  have w : fcard g Set.univ = Fintype.card (Parts L) := (count_parts _).symm
  rw [w]
  have a := Fintype.card_le_of_surjective _ q
  refine ⟨a,?_⟩
  intro u i j
  have z := ((Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨q,le_antisymm u a⟩).1
  rw [←d i,←d j,z.eq_iff,block_eq (fconnect_sym h)]

end Frontier

end Xinghan.Plane
