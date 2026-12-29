import FifteenCutPadding

/-!
对已有相同净点数的片段，只接上刚好补足总点数的两列。三个可行起点的指示位已足够。对任意至少三列的平衡片段，三位也不能少。
-/
namespace Xinghan.Marked.Cut

open Wheel

def adjusted (u v : Strip) := ∀ t : Strip, t.length=2 →
    shift u+shift t=0 → solo (u++t)=solo (v++t)

theorem must_balance {u : Strip} (l : solo u=1) : shift u=0 := by
  apply Classical.byContradiction
  intro h
  have b (i : Nat) : back u i=false := by
    apply Bool.eq_false_iff.mpr
    intro t
    rw [back,decide_eq_true_eq] at t
    have e := displacement t
    omega
  simp [solo,fixed,b] at l

theorem paid {u v : Strip} (h : shift u=shift v) : adjusted u v ↔ matched u v := by
  refine ⟨fun a s l => ?_, fun a t l _ => a t l⟩
  by_cases p : shift u+shift s=0
  · exact a s l p
  have both {x : Strip} (e : shift x=shift u) : solo (x++s)=0 := by
    have k : solo (x++s)≠1 := by
      intro w;apply p;rw [← e,← shift_join,must_balance w]
    unfold solo at *
    cases p' : decide (fixed (x++s)=1) <;> rw [p'] at k <;> first | rfl | exact (k rfl).elim
  rw [both (x:=u) rfl,both h.symm]

theorem domain_exact {u v : Strip} (h : shift u=shift v) : adjusted u v ↔ dom u=dom v := by
  rw [paid h]
  exact ⟨fun a => dom_same (all_entries a),
    fun e => (key_complete ..).mpr (same_key (masked e (fun _ => h)))⟩

def balanced : Nat → Nat × List Nat
  | 0 => (0,[2,3])
  | 1 => (1,[1,3])
  | 2 => (0,[1,2])
  | 3 => (1,[1,1])
  | 4 => (0,[0,5])
  | 5 => (3,[3,3])
  | _ => (0,[1,6])

theorem seven (k i : Nat) (h : i<7) :
    let s := padded k (balanced i)
    s.length=k+3 ∧ shift s=0 ∧ dom s=i := by
  have all : ∀ j : Fin 7,
      let t := balanced j
      (t.1=0 ∨ t.1=1 ∨ t.1=3) ∧ t.2.length=2 ∧ shift (make (t.1::t.2))=0 ∧
        dom (make (t.1::t.2))=j.val := by decide
  obtain ⟨p,l,u,v⟩ := all ⟨i,h⟩
  change (balanced i).2.length=2 at l
  dsimp only [padded]
  rw [(pad_degree ..).1,(pad_degree ..).2,dom_same (unchanged p _ _)]
  exact ⟨by omega,u,v⟩

def level (k : Nat) (u : Strip) := u.length=k+3 ∧ shift u=0

theorem three_bits (k b : Nat) (f : Strip → Nat) (size : ∀ u, level k u → f u<2^b)
    (h : ∀ u v, level k u → level k v → f u=f v → adjusted u v) : 3≤b := by
  have levels (i : Nat) (hi : i<7) : level k (padded k (balanced i)) := by
    obtain ⟨l,t,_⟩ := seven k i hi
    exact ⟨l,t⟩
  have e : 7≤2^b := by
    apply bits_bound (fun i => f (padded k (balanced i))) (fun _ l => size _ (levels _ l))
    intro i hi j hj s
    have p := levels _ hi
    have q := levels _ hj
    have t := (domain_exact (p.2.trans q.2.symm)).mp (h _ _ p q s)
    rw [(seven k i hi).2.2,(seven k j hj).2.2] at t
    exact t
  by_cases l : b≤2
  · have g : 2^b≤4 := Nat.pow_le_pow_right (by decide) l
    omega
  omega

end Xinghan.Marked.Cut
