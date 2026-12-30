import RimProbeFolds

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {U W : V → Prop} {r s : V}

def noChange (L : V → V → Prop) (U : V → Prop) (v w : V) :=
  Kempe.Adj L v w ∧ (U v ↔ U w)

lemma still_on (h : Kempe.Walk L W r s) (k : ∀ i j, W i → W j → (U i ↔ U j)) :
    connect (noChange L U) r s := by
  induction h with
  | start _ => exact connect_refl _
  | step w e y g => exact connect_trans g (connect_of_rel ⟨e,k _ _ w.ends y⟩)

lemma unchanged (h : connect (noChange L U) r s) : U r ↔ U s := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ e g => exact g.trans e.2

lemma consecutive (e : nextTo i j) : i.val + 1 = j.val := by
  have h := e.1
  let m : Fin n := ⟨i.val+1,by omega⟩
  have v : i.val + 1 = m.val := rfl
  have y := e.2 m (by omega)
  omega

variable [Fintype V]

theorem apex_split (hr : Neighbours R) (p : Drawn R) (z : ApexRim R x u)
    (sub : ∀ i j, L i j → R i j) (k : ∀ i j, L i j → i ≠ x ∧ j ≠ x)
    (e : a < b) (f : b < c) (g : c < d) :
    Kempe.Noncrossing L (u a) (u b) (u c) (u d) := by
  rintro ⟨U,W,w,y,no⟩
  have pass := apex_order (L:=noChange L U) hr p z
    (fun i j h => h.1.elim (sub i j) (fun r => hr.back _ _ (sub j i r)))
    (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
    (fun i j h => h.1.elim (fun r => (k i j r).2) (fun r => (k j i r).1))
  have m := pass.flat e f g (still_on w (fun _ _ t u => iff_of_true t u))
    (still_on y (fun i j t u => iff_of_false (fun v => no i v t) (fun v => no j v u)))
  exact no _ ((unchanged m).mp w.begins) y.begins

theorem apex_arc (hr : Neighbours R) (p : Drawn R) (z : ApexRim R x u)
    (sub : ∀ i j, L i j → R i j) (k : ∀ i j, L i j → i ≠ x ∧ j ≠ x)
    (s : ∀ {i j : Fin n}, i.val + 1 = j.val → L (u i) (u j)) :
    RimArc L u :=
  ⟨fun _ _ h => .inl (s (consecutive h)),fun _ _ _ _ => apex_split hr p z sub k⟩

end Frontier

end Xinghan.Plane
