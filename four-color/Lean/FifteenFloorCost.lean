import FifteenFloorPool

/-!
一批人若在小于四点的所有问题上同答，则两人至少花四点，三人至少花八点。只剩四点且有一对同答时，不能再带第三人。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

def Pack (g : Event) (k : Int) := ∃ h, Holds h g ∧ Costly 4 h ∧ k≤cards h
def Tied (g : Event) := ∃ h d, Holds h g ∧ Holds d g ∧ Apart h d ∧
  Costly 4 h ∧ Costly 4 d ∧ 3≤cards h ∧ 2≤cards d

theorem pack_big {k : Int} (u : Pack g k) : k≤cards g := by
  obtain ⟨h,e,_,p⟩ := u
  exact Int.le_trans p (smaller _ _ e)

theorem pack_le {k t : Int} (u : Pack g k) (f : t≤k) : Pack g t := by
  obtain ⟨h,e,d,p⟩ := u
  exact ⟨h,e,d,Int.le_trans f p⟩

theorem pack_price {k : Int} (e : exact g s) (t : Pack g k) (b : (2:Int)^n<k) :
    4*(n+1)≤worst fee s := by
  obtain ⟨h,i,p,q⟩ := t
  apply Nat.le_of_not_gt
  intro f
  exact Int.not_lt_of_ge (Int.le_trans q (scaled (use_sub i e) p f)) b

theorem carry {k : Int} (t : Pack g k) (f : fee p<4) :
    ∃ z : Bool, Pack (branch g (shape p) z) k := by
  obtain ⟨h,i,v,b⟩ := t
  obtain ⟨z,a⟩ := v p f
  exact ⟨z,h,follows i a,v,b⟩

theorem leaf (e : exact g stop) : cards g≤1 :=
  lonely g (fun a b u v => e a b u v rfl)

theorem first_four (e : exact g s) (w : worst fee s≤4) (u : PaidOnly g)
    (v : Pack g 2) : cards g≤2 := by
  induction s with
  | stop => have := leaf e; omega
  | fork p k ih =>
    rw [worst] at w
    by_cases f : fee p=0
    · exact ih false (use_sub (skip u f) (less e false)) (by omega)
    by_cases t : fee p<4
    · obtain ⟨a,b⟩ := carry v t
      have h := pack_price (n:=0) (less e a) b (by decide)
      cases a <;> omega
    have cap (z : Bool) : cards (branch g (shape p) z)≤1 := by
      apply scaled (n:=0) (less e z) (pay_one (under u _ _))
      cases z <;> omega
    rw [divided g (shape p)]
    have := cap true
    have := cap false
    omega

end Xinghan.Marked.Listen.Hear.Floor
