import FifteenReserve

/-!
一条共同横档，两边都不丢失已有记录。由 L 的三次方在权函数的支持上为 1，
原表可以从新表再乘两次 L 恢复。正向付一颗点，反向付两颗点。
只看与几何次数同余的读数时，首个读数只可能前移一格或后移两格。
-/

namespace Xinghan.Marked
open Q

variable {n j m u : Nat} {l k : Cloud n} {L : Points n → Q}
variable {a b : (Points n → Q) → Prop}

theorem pull_plain (g : Actual a) (r : reducedRows l)
    {f : Points n → Q} {d : Nat} (y : Pay n d f)
    (w : echo (sense l f) = 1) : hitsAt l a d := by
  apply Classical.byContradiction
  intro z
  exact one_nz (w.symm.trans (hidden_pay ((hidden_iff g r).mpr z) y))

theorem pay_bridge (g : Actual a) (h : Actual b) (r : reducedRows l)
    {d : Nat} (y : Pay n d L) (add : ∀ x, cloudAt k x = cloudAt l x * L x)
    (v : hitsAt k b j) : hitsAt l a (d+j) := by
  obtain ⟨t,rfl,ok,e⟩ := v
  have p := pay_product y (pay_inputs t (fun f z => h.affine f (ok f z)))
  apply pull_plain g r p
  simpa only [sense,add,massoc] using e

theorem restore_twice (add : ∀ x, cloudAt k x = cloudAt l x * L x)
    (alive : ∀ x, cloudAt l x ≠ 0 → L x ≠ 0) :
    ∀ x, cloudAt l x = cloudAt k x * (L x * L x) := by
  intro x
  rw [add,massoc]
  by_cases e : cloudAt l x = 0
  · rw [e,zero_mul]
  have h := alive x e
  have cube {i : Q} (v : i ≠ 0) : i * (i * i) = 1 := by
    rcases i with _|(_|_|_) <;> first | rfl | exact False.elim (v rfl)
  rw [cube h,mul1]

theorem step_bounds (g : Actual a) (h : Actual b)
    (r : reducedRows l) (s : reducedRows k) (y : Pay n 1 L)
    (add : ∀ x, cloudAt k x = cloudAt l x * L x)
    (alive : ∀ x, cloudAt l x ≠ 0 → L x ≠ 0)
    (old : thresholdAt l a m) (new : thresholdAt k b u) :
    m ≤ 1+u ∧ u ≤ 2+m := by
  constructor
  · exact (old _).mp (pay_bridge g h r y add ((new _).mpr (Nat.le_refl u)))
  exact (new _).mp (pay_bridge h g s (pay_product y y)
    (restore_twice add alive) ((old _).mpr (Nat.le_refl m)))

def firstInClass (m j : Nat) := m ≤ j ∧ j < m+3

theorem three_step {J K : Nat} (bound : m ≤ 1+u ∧ u ≤ 2+m)
    (p : firstInClass m J) (q : firstInClass u K)
    (time : (K+1)%3 = J%3) :
    K+1 = J ∨ K = J+2 := by
  unfold firstInClass at p q
  omega

theorem lost_one_round {J K : Nat}
    (g : Actual a) (h : Actual b)
    (r : reducedRows l) (s : reducedRows k) (y : Pay n 1 L)
    (add : ∀ x, cloudAt k x = cloudAt l x * L x)
    (alive : ∀ x, cloudAt l x ≠ 0 → L x ≠ 0)
    (old : thresholdAt l a m) (new : thresholdAt k b u)
    (p : firstInClass m J) (q : firstInClass u K)
    (time : (K+1)%3 = J%3) :
    (K+1 = J ∧ (0 < J ∧ hitsAt k b (J-1))) ∨
    (K = J+2 ∧ ¬ (0 < J ∧ hitsAt k b (J-1))) := by
  have z := step_bounds g h r s y add alive old new
  rcases three_step z p q time with e|e
  · left
    exact ⟨e,by omega,(new _).mpr (by unfold firstInClass at q; omega)⟩
  right
  refine ⟨e,?_⟩
  rintro ⟨f,v⟩
  have v' := (new _).mp v
  unfold firstInClass at q
  omega

end Xinghan.Marked
