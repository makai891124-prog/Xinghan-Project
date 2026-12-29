import FifteenLatitudeProgram

/-!
相邻层的两个选项与一对初始位给出所有最小修复及第二位读数，一一对应。计数指逐顶点有名字的完整记录，不按球面旋转取商。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

abbrev Record (n k : Nat) := (Site n (k+1) → Bool) × (Site n (k+1) → Bool)

def expand (z : Program n k) : Record n k :=
  (changed (run z.1 z.2.1),compiled (run z.1 z.2.1) z.2.2)

def Minimum (h : 2≤n) (a : Record n k) :=
  Safe h a.1 a.2 ∧ cost a.1 ≤ k+1

theorem attained (h : 2≤n) (o : n%2=1) (z : Program n k) :
    Minimum h (expand z) ∧ cost (expand z).1=k+1 :=
  ⟨⟨solves h o (line _ _) _,Nat.le_of_eq (unit_cost _ _ _)⟩,unit_cost ..⟩

theorem command_eq {c d : Nat → Fin n} (e : changed (k:=k+1) c=changed d) :
    commands k c = commands k d := by
  funext i
  rw [commands,commands,unique_first e _ (by omega),unique_first e _ (by omega)]

theorem expand_injective (h : 2≤n) (a b : Program n k) (z : expand a = expand b) : a=b := by
  rcases a with ⟨x,l,w⟩
  rcases b with ⟨y,t,v⟩
  obtain ⟨e,q⟩ := Prod.mk.inj z
  have xy : x=y := unique_first e 0 (by omega)
  have lt := command_eq e
  change commands k (run x l) = commands k (run y t) at lt
  rw [cmd_back h,cmd_back h] at lt
  subst y t
  have u : value x w = value x v := by
    funext i
    exact congrFun q (.ring ⟨0,by omega⟩ i)
  have d := congrArg (extract x) u
  rw [recovers h,recovers h] at d
  rw [d]

theorem expand_onto (o : n%2=1) {a : Record n k} (z : Minimum h a) :
    ∃ b, expand b = a := by
  rcases a with ⟨p,q⟩
  obtain ⟨c,m,t⟩ := minimum o z.1 z.2
  have p0 := same_first (k:=k+1) (c:=run (c 0) (commands k c)) (d:=c)
    (fun i l => rebuild m (by omega))
  let d := run (c 0) (commands k c)
  have t0 : changed (k:=k+1) d=p := p0.trans t.symm
  have val : Safe h (changed d) q := by rw [t0]; exact z.1
  exact ⟨⟨c 0,commands k c,data d q ⟨0,by omega⟩⟩,Prod.ext t0 (decoded o val (by omega))⟩

theorem all_programs (h : 2≤n) (o : n%2=1) (k : Nat) :
    (∀ z : Program n k, Minimum h (expand z)) ∧
    (∀ a b : Program n k, expand a = expand b → a=b) ∧
    (∀ a : Record n k, Minimum h a → ∃ b, expand b = a) :=
  ⟨fun z => (attained h o z).1,expand_injective h,fun _ => expand_onto o⟩

end Xinghan.Marked.Latitude
