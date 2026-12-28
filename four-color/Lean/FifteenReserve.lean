import FifteenCapacityShift

/-!
固定一条实边读 1。若成功的总点数是 D，可指定在这条边上的点数
恰是从零到 D-M。三颗指定点不可能成功的几何输入来自原点圆点关系；
等价地，可以检查同一余类的前一个点数还不到门槛。
-/

namespace Xinghan.Marked
open Q

variable {n d m k : Nat} {l : Cloud n} {allow : (Points n → Q) → Prop}

def keepOnUnit (l : Cloud n) (allow : (Points n → Q) → Prop) (d k : Nat) :=
  ∃ t : List (Points n → Q), t.length + k = d ∧ (∀ f ∈ t, allow f) ∧
    echo (sense l (readDots ((List.replicate k (fun _ => 1)) ++ t))) = 1

theorem anchor_remove (k : Nat) (t : List (Points n → Q)) :
    readDots ((List.replicate k (fun _ => 1)) ++ t) = readDots t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [List.replicate_succ,List.cons_append,readDots,one_mul,ih]

theorem reserve_rule (b : thresholdAt l allow m) :
    keepOnUnit l allow d k ↔ m + k ≤ d := by
  constructor
  · rintro ⟨t,sz,a,h⟩
    rw [anchor_remove] at h
    have v := (b t.length).mp ⟨t,rfl,a,h⟩
    omega
  intro e
  obtain ⟨t,s,a,h⟩ := (b (d-k)).mpr (by omega)
  exact ⟨t,by omega,a,by rw [anchor_remove,h]⟩

theorem first_three (b : thresholdAt l allow m) (ok : hitsAt l allow d) :
    (¬ keepOnUnit l allow d 3) ↔ (d = m ∨ d = m+1 ∨ d = m+2) := by
  have s := (b _).mp ok
  rw [reserve_rule b]
  omega

theorem prior_degree (b : thresholdAt l allow m) :
    keepOnUnit l allow d 3 ↔ 3 ≤ d ∧ hitsAt l allow (d-3) := by
  rw [reserve_rule b,b]
  omega

theorem reserve_exact (b : thresholdAt l allow m) (ok : hitsAt l allow d) :
    keepOnUnit l allow d (d-m) ∧ ¬ keepOnUnit l allow d (d-m+1) := by
  have s := (b _).mp ok
  rw [reserve_rule b,reserve_rule b]
  omega

theorem unchanged_anchor {n' m' : Nat} {l' : Cloud n'} {allow' : (Points n' → Q) → Prop}
    (b : thresholdAt l allow m) (b' : thresholdAt l' allow' m')
    (ok : hitsAt l allow d)
    (h : ∀ t, keepOnUnit l allow d t ↔ keepOnUnit l' allow' d t) :
    m = m' := by
  have a := (b d).mp ok
  have e : m' + (d-m) ≤ d :=
    (reserve_rule b').mp ((h _).mp (reserve_exact b ok).1)
  have v : m + (d-m') ≤ d :=
    (reserve_rule b).mp ((h _).mpr ((reserve_rule b').mpr (by omega)))
  omega

theorem only_three_levels {n' m' : Nat} {l' : Cloud n'} {allow' : (Points n' → Q) → Prop}
    (b : thresholdAt l allow m) (b' : thresholdAt l' allow' m')
    (ok : hitsAt l allow d) (ok' : hitsAt l' allow' d)
    (h : ¬ keepOnUnit l allow d 3) (h' : ¬ keepOnUnit l' allow' d 3) :
    m ≤ m'+2 ∧ m' ≤ m+2 := by
  have u := (first_three b ok).mp h
  have v := (first_three b' ok').mp h'
  omega

end Xinghan.Marked
