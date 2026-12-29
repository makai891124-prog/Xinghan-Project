import FifteenOriginRepair

/-!
对允许的每条闭路，要求二倍有向面积与步数同奇偶，恰好等价于颜色冲突的符号积为正。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}
variable [DecidableEq S] {c : S → Q}

theorem target_steps (g : Loopless A) (h : 0 < n) (m : Allowed A h p) :
    holonomy (circuit h p allOn) = spin (low n) := by
  let one := fun (_ : Nat) => (1 : Int)
  have k : ∀ i, plusInt i one = i := by
    intro i
    induction i with
    | zero => rfl
    | succ j ih => rw [plusInt,ih]; rfl
  rw [← k n,← product_int]
  apply signProd_congr
  intro i u
  rw [dite_eq_left u,circuit,allOn,decide_eq_true (g _ _ (m _))]
  rfl

omit [DecidableEq S] in
theorem cancel_sign (x y : Sign) : x*y = .pos ↔ x=y := by cases x <;> cases y <;> decide

theorem sign_iff (g : Loopless A) (h : 0 < n) (m : Allowed A h p) :
    holonomy (circuit h p (defects c)) = .pos ↔
      holonomy (circuit h p (lobe c)) = spin (low n) := by
  rw [defects,hol_add,cancel_sign,target_steps g h m,circuit_eq,eq_comm]

def parityLabel (x y : S → Int) (i : S) := decode (low (x i)) (low (y i))

omit [DecidableEq S] in
theorem parity_pair (x y : S → Int) :
    lobe (parityLabel x y) = projectPair x y := by
  simp only [lobe,parityLabel,bits_read,projectPair]

theorem edge_area (x y : S → Int) (g : Loopless A) (h : 0 < n) (m : Allowed A h p) :
    holonomy (circuit h p (defects (parityLabel x y))) = .pos ↔
      low (twiceArea h p x y) = low n := by
  rw [sign_iff g h m,parity_pair,shoelace,spin_inj]

def ParityArea (A : S → S → Prop) (x y : S → Int) :=
  ∀ n, ∀ h : 0 < n, ∀ p : Fin n → S, Allowed A h p →
    low (twiceArea h p x y) = low n

theorem convert (g : Loopless A) (x y : S → Int) :
    Sound A (defects (parityLabel x y)) ↔ ParityArea A x y :=
  ⟨fun s k h q m => (edge_area x y g h m).mp (s k h q m),
   fun s k h q m => (edge_area x y g h m).mpr (s k h q m)⟩

end Xinghan.Marked.Moving
