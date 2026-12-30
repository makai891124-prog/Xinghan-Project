import RimProbeBoxTileLink

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

theorem floorCode.tied (n : ℕ) : triTied (floorCode (fun i : Fin (n+3) => i+1)) := by
  intro J c d
  have h : tileRead (fun i : Fin (n+3) => i+1) c := d
  have p (i : Fin (n+3)) : c (i,.inl 0) = c (i+1,.inl 0) := h.base i 4
  have u (i : Fin (n+3)) : c (0,.inl 0) = c (i,.inl 0) := by
    obtain ⟨k,f⟩ := i
    induction k with
    | zero => rfl
    | succ k ih =>
      have a : k < n+3 := by omega
      have b : (⟨k,a⟩ : Fin (n+3))+1 = ⟨k+1,f⟩ := by
        ext
        rw [Fin.val_add,Fin.val_one,Fin.val_mk,Fin.val_mk,Nat.mod_eq_of_lt f]
      rw [←b]
      exact (ih a).trans (p _)
  intro a b
  exact (h.cell a).symm.trans ((u a.1).symm.trans ((u b.1).trans (h.cell b)))

theorem aroundBelt.plane (n : ℕ) : Drawn (fromEdge (aroundBelt n)) := by
  let s := fun i : Fin (n+3) => i+1
  have t : Surjective s := fun i => ⟨i-1,sub_add_cancel _ _⟩
  refine triMap.drawn (h:=floorMatch t) (e:=wallEnds s)
    (floorCode.tied n) (floorCode.steps s) (wallEnds.hits s) (wallEnds.all s) ?_
  simp [StripWall,BandPort,StripFace,InSpot,Patched,Belt,
    Fintype.card_sum,Fintype.card_prod]
  omega
end Frontier

end Xinghan.Plane
