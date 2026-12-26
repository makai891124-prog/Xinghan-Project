import OrbitCK
import EscapeCK
import Surgery

/-!
# 同一张图上反复改道的轨道
只用四步、五阶旋转和归纳。没有把“所有着色均失败”当前提。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Link Two Walk switchAt)

noncomputable def trace (n : Nat) := Return.run advance f0 n

theorem at_zero : trace 0 = f0 := rfl
theorem at_next (n : Nat) : trace (n+1) = advance (trace n) := rfl
theorem at_one : trace 1 = f1 := update0
theorem at_two : trace 2 = f2 := by rw [at_next 1,at_one,update1]
theorem at_three : trace 3 = f3 := by rw [at_next 2,at_two,update2]

/-- 四次操作后，全图及五个起读位置同步旋转两格。 -/
theorem rotate_four (n : Nat) : trace (n+4) = spin (trace n) := by
  induction n with
  | zero => rw [at_next 3,at_three,update3,at_zero]
  | succ n ih => rw [Nat.succ_add,at_next (n+4),ih,advance_spin,at_next n]

theorem periodic (n : Nat) : trace (n+20) = trace n := by
  rw [show n+20 = n+4+4+4+4+4 from rfl]
  simp only [rotate_four,spin_five]

theorem proper (n : Nat) : Kempe.Proper E (trace n).c := by
  induction n with
  | zero => exact initial_proper
  | succ n ih => exact Kempe.switchAt_proper ih _ _ _

def hue (a : Color) : Nat := 2 * a.2.toNat + a.1.toNat

def Marks (z : Frame) (n : Nat) : Prop :=
  z.p.val = (3 * n) % 5 ∧ z.r = rot z.p ∧ z.c z.p = z.c z.r ∧
  hue (z.c z.p) = n % 4 ∧ Cuts.Six E rim z.c

theorem spin_marks {z : Frame} {n : Nat} (h : Marks z n) : Marks (spin z) (n+4) := by
  obtain ⟨p,r,same,a,blocked⟩ := h
  refine ⟨?_,congrArg rot r,?_,?_,spin_blocked z blocked⟩
  · change (rot z.p).val = _
    unfold rot
    split
    · dsimp; omega
    · omega
  · simp only [spin,Function.comp_apply,inv_rot,same]
  · simp only [spin,Function.comp_apply,inv_rot,a,Nat.add_mod_right]

theorem always (n : Nat) : Marks (trace n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [at_zero]; exact ⟨rfl,rfl,rfl,rfl,blocked0⟩
    | 1 => rw [at_one]; exact ⟨rfl,rfl,rfl,rfl,blocked1⟩
    | 2 => rw [at_two]; exact ⟨rfl,rfl,rfl,rfl,blocked2⟩
    | 3 => rw [at_three]; exact ⟨rfl,rfl,rfl,rfl,blocked3⟩
    | k+4 => rw [rotate_four]; exact spin_marks (ih k (by omega))

theorem six_forever (n : Nat) : Cuts.Six E rim (trace n).c :=
  (always n).2.2.2.2

theorem no_immediate (n : Nat) : ¬ Kempe.CanFree E (trace n).c rim := by
  rintro ⟨a,b,ne,free⟩
  obtain ⟨u,v,hu,hv,au,bv,path⟩ := six_forever n a b ne
  exact (Kempe.free_iff_no_link ne).mp free u v hu hv au bv path

/-- 最小正周期为 20，连只比较五个实色的读数也成立。 -/
theorem rim_iff (n : Nat) :
    (∀ i, rim i → (trace n).c i = initial i) ↔ 20 ∣ n := by
  constructor
  · intro same
    obtain ⟨p,r,eq,t,_⟩ := always n
    have mp : rim (trace n).p := by unfold rim; omega
    have mr : rim (trace n).r := r.symm ▸ (rot_rim _).mpr mp
    rw [same _ mp,same _ mr,r] at eq
    have only : ∀ i, rim i → initial i = initial (rot i) → i = 0 := by decide
    have zero := only _ mp eq
    rw [same _ mp,zero] at t
    rw [zero] at p
    change 0 = _ at p
    change 0 = _ at t
    omega
  · rintro ⟨m,rfl⟩
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih => rw [Nat.mul_succ,periodic]; exact ih

theorem full_iff (n : Nat) : (trace n).c = initial ↔ 20 ∣ n := by
  constructor
  · intro same
    exact (rim_iff n).mp (fun i _ => congrFun same i)
  · rintro ⟨m,rfl⟩
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ,periodic]; exact ih

/-- 任意只依赖当前完整状态的自然数势，若沿此轨道不增，便处处等值。 -/
theorem no_dissipation (φ : Frame → Nat)
    (down : ∀ i, φ (trace (i+1)) ≤ φ (trace i)) (k : Nat) :
    φ (trace (k+1)) = φ (trace k) := by
  have closed : Return.run advance (trace k) 20 = trace k := by
    unfold trace
    rw [← Return.run_add]
    exact periodic k
  apply Surgery.closed_level (φ := φ) closed _ 0 (by omega)
  intro i _
  unfold trace
  rw [← Return.run_add]
  exact down (k+i)

end Xinghan.Corona
