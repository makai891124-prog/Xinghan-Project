import FifteenSelectorMask

/-!
空读数有歧义时，接一段重复原末位的命令。分歧后的第一步也被隐藏，以后两边的公开输出持续相同。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem wider (r : Nat) (x : Bool) (w : History) : width r w ≤ width r (x::w) := by
  rw [width,width,List.length_cons]
  omega

theorem cover (a : ambiguous p q r (x::w)) (d : Bool) :
    showNow p q r x (d::x::w)=none := by
  have t := Nat.le_trans a (Nat.mul_le_mul_left p (wider r d (x::w)))
  by_cases b : d=x
  · apply hidden.mpr
    apply Nat.le_trans _ t
    apply Nat.mul_le_mul_left
    rw [rank,b,show jump x (x::x::w)=false from by cases x <;> rfl]
    simp
  have y : jump d (x::w)=true := by cases x <;> cases d <;> simp_all [jump]
  exact (equiv_all (w:=d::x::w) (p:=p) (q:=q) (r:=r)).mp
    (Nat.le_trans (Nat.mul_le_mul_left q (Nat.add_le_add_left (lows_change y) 1)) t) x

theorem repeat_same (b : w.length=v.length)
    (a : record p q r (x::w)=record p q r (x::v)) (i : Nat) :
    record p q r (List.replicate i x ++ (x::w)) =
      record p q r (List.replicate i x ++ (x::v)) := by
  induction i with
  | zero => exact a
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,record,record,ih]
    have f (s : History) : jump x (List.replicate i x ++ (x::s))=false := by
      cases i <;> cases x <;> rfl
    have g : width r (List.replicate i x ++ (x::w)) =
        width r (List.replicate i x ++ (x::v)) := by
      simp only [width,List.length_append,List.length_cons,b]
    rw [showNow,showNow,keep,keep,rank,rank,f,f,g]
    simp

theorem obscure (a : ambiguous p q r (x::w)) :
    ∀ t, record p q r (t++(List.replicate (r+1) x ++ (false::x::w))) =
      record p q r (t++(List.replicate (r+1) x ++ (true::x::w))) := by
  apply remains (by simp)
  have z : record p q r (x::false::x::w) = record p q r (x::true::x::w) := by
    change showNow p q r x (false::x::w) :: record p q r (false::x::w) =
      showNow p q r x (true::x::w) :: record p q r (true::x::w)
    rw [cover a,cover a,double_record.mpr a]
  have e (t : History) : List.replicate (r+1) x ++ t =
      List.replicate r x ++ (x::t) := by
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
  rw [e,e]
  exact repeat_same (w:=false::x::w) (v:=true::x::w) rfl z r

end Xinghan.Marked.Selector
