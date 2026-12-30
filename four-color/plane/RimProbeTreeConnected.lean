import RimProbeTreePass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}

lemma walk_present (z : CriticalNet R S) (t : a ∈ S) (r : Walk (omitAt R x) F a b) :
    b ∈ S := by
  cases r with
  | start => exact t
  | step _ e _ => exact e.elim (fun d => (z.names _ _ d.2.2).2) (fun d => (z.names _ _ d.2.2).1)

variable [Fintype V]

theorem FullFan.pass_cost
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) :
    2*(recolouredSet S x (B n) (B (n+10))).card ≤
      (passingArcs R x S B (loopTick n).val).card + 2 := by
  obtain ⟨a,f⟩ := h.any_move z b n
  obtain ⟨j,m,r⟩ := recolouredSet.mem.mp f
  have o := h.move_connected z k c d b u (a:=a) ⟨j,r⟩
  have l (v : V) : Link (omitAt R x) (B n) q0 q2 a v ↔
      v ∈ recolouredSet S x (B n) (B (n+10)) := by
    rw [recolouredSet.mem]
    exact ⟨fun i => ⟨((o _).mp i).1,walk_present z.toCriticalNet m i,((o _).mp i).2⟩,
      fun i => (o _).mpr ⟨i.1,i.2.2⟩⟩
  have y (v w) (e : omitAt R x v w) : omitAt R x w v :=
    ⟨e.2.1,e.1,z.simple.back _ _ e.2.2⟩
  have s := connected_growth y l
  obtain ⟨v,w⟩ := h.move_sides z k c d b u
  have t := passingArcs.contains (S:=S) v w (b.mark_run.apart n)
  have e := t.trans (passingArcs.short (h.twenty z k d b) n)
  exact (s.count y f).trans (Nat.add_le_add_right (Finset.card_le_card e) 2)
end Frontier

end Xinghan.Plane
