import PathsCK
import TraceCK

/-!
# 不同起读时刻的真实改道

从第 n 刻起每隔五步取一帧，共取四帧。把下一行四帧的底图同步旋转，
就得到了本行左移一格。因为 1 + 4 = 5，末帧则由二十步周期接回首帧。
因此只需将首行的割证书沿图自同构搬运，便可处理任意起读时刻。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Walk Two)

theorem trace_zero : trace 0 = snap0 := at_zero

theorem trace_five : trace 5 = snap5 := by
  rw [rotate_four 1,at_one]
  rfl

theorem trace_ten : trace 10 = snap10 := by
  rw [rotate_four 6,rotate_four 2,at_two]
  rfl

theorem trace_fifteen : trace 15 = snap15 := by
  rw [rotate_four 11,rotate_four 7,rotate_four 3,at_three]
  rfl

noncomputable def sweep (n : Nat) := [trace n,trace (n+5),trace (n+10),trace (n+15)]

theorem sweep_zero : sweep 0 = snapshots := by
  change [trace 0,trace 5,trace 10,trace 15] = snapshots
  rw [trace_zero,trace_five,trace_ten,trace_fifteen]
  rfl

/-- 使用每一帧自己的端点和色名。 -/
def currentBC (z : Frame) (i : V) : Prop := Two z.c (z.c z.q) (z.c z.s) i

structure Divert (z w : Frame) : Prop where
  sameQ : z.q = w.q
  sameS : z.s = w.s
  left : Walk E (currentBC z) z.q z.s
  right : Walk E (currentBC w) w.q w.s
  different : ¬ Walk E (fun i => currentBC z i ∧ currentBC w i) z.q z.s

theorem Divert.reverse {z w : Frame} (h : Divert z w) : Divert w z := by
  refine ⟨h.sameQ.symm,h.sameS.symm,h.right,h.left,?_⟩
  have eq : (fun i => currentBC w i ∧ currentBC z i) =
      (fun i => currentBC z i ∧ currentBC w i) := funext fun _ => propext And.comm
  rw [← h.sameQ,← h.sameS,eq]
  exact h.different

theorem Divert.ne {z w : Frame} (h : Divert z w) : z ≠ w := by
  intro eq
  subst w
  exact h.different (by simpa only [and_self] using h.left)

theorem spin_current (z : Frame) (i : V) :
    currentBC (spin z) (rot i) ↔ currentBC z i := by
  simp only [currentBC,Two,spin,Function.comp_apply,inv_rot]

theorem spin_route (z : Frame) :
    Walk E (currentBC (spin z)) (spin z).q (spin z).s ↔ Walk E (currentBC z) z.q z.s := by
  unfold currentBC
  simp only [spin,Function.comp_apply,inv_rot]
  exact spin_link _ _ _ _ _

theorem spin_joint {z w : Frame} {x y : V}
    (path : Walk E (fun i => currentBC z i ∧ currentBC w i) x y) :
    Walk E (fun i => currentBC (spin z) i ∧ currentBC (spin w) i) (rot x) (rot y) := by
  have move (i) (hi : currentBC z i ∧ currentBC w i) :=
    And.intro ((spin_current z i).mpr hi.1) ((spin_current w i).mpr hi.2)
  induction path with
  | start h => exact .start (move _ h)
  | step _ edge h ih =>
    exact ih.step (edge.imp (rot_edge _ _).mpr (rot_edge _ _).mpr) (move _ h)

theorem Divert.of_spin {z w : Frame} (h : Divert (spin z) (spin w)) : Divert z w :=
  ⟨rot_injective h.sameQ,rot_injective h.sameS,(spin_route _).mp h.left,
    (spin_route _).mp h.right,fun joint => h.different (spin_joint joint)⟩

theorem first_sweep : snapshots.Pairwise Divert := by
  apply List.Pairwise.imp_of_mem _ no_joint_list
  intro z w hz hw no
  obtain ⟨zq,zs⟩ := fixed_ends z hz
  obtain ⟨wq,ws⟩ := fixed_ends w hw
  have ez : currentBC z = BC z := by unfold currentBC BC; rw [zq,zs]
  have ew : currentBC w = BC w := by unfold currentBC BC; rw [wq,ws]
  refine ⟨zq.trans wq.symm,zs.trans ws.symm,?_,?_,?_⟩
  · rw [ez,zq,zs]
    exact four_routes z hz
  · rw [ew,wq,ws]
    exact four_routes w hw
  · rw [ez,ew,zq,zs]
    exact no

theorem sweep_shift (n : Nat) :
    (sweep (n+1)).map spin = [trace (n+5),trace (n+10),trace (n+15),trace n] := by
  simp only [sweep,List.map_cons,List.map_nil,← rotate_four,Nat.add_assoc]
  rw [periodic n]

/-- 任何起读时刻，四个截面任意两份都在同一对端点间有路，却没有同一条路。 -/
theorem sweep_all (n : Nat) : (sweep n).Pairwise Divert := by
  induction n with
  | zero => rw [sweep_zero]; exact first_sweep
  | succ n ih =>
    have mapped : ((sweep (n+1)).map spin).Pairwise Divert := by
      rw [sweep_shift]
      exact (List.pairwise_append_comm (R := Divert) (l₁ := [trace n])
        (l₂ := [trace (n+5),trace (n+10),trace (n+15)]) Divert.reverse).mp ih
    exact (List.pairwise_map.mp mapped).imp Divert.of_spin

theorem sweep_distinct (n : Nat) : (sweep n).Nodup := (sweep_all n).imp Divert.ne

theorem sweep_forever (n : Nat) : Divert (trace n) (trace (n+5)) :=
  (List.pairwise_cons.mp (sweep_all n)).1 _ List.mem_cons_self

end Xinghan.Corona
