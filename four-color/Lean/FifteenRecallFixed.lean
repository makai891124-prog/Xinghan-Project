import FifteenRecallPolicy

/-!
固定同一张含 k+l+1 条纬线的面表。读灯后余下的步子一律直走，读数和此前的轨迹不变。各记录取同一个初始朝向时可直接比较。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

open Latitude
open Xinghan.Boundary (Color)

theorem trail_prefix (x : Fin n) (a : i≤w.length) (u : History) :
    trail x (u++w) i=trail x w i := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    rw [List.cons_append,before _ d (by rw [List.length_append]; omega)]
    exact ih

theorem turn_prefix (x : Fin n) (z : Color) (a : i≤w.length) (u : History) :
    spin (trail x (u++w)) z i=spin (trail x w) z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [spin,spin,ih (by omega),trail_prefix x (by omega : i≤w.length),trail_prefix x a]

def extendTo (l : Nat) (t w : History) :=
  List.replicate (l-t.length) false ++ (t++w)

def Lit (x : Fin n) (z : Color) (d : Nat) (v : History) :=
  trail x v d=x ∧ spin (trail x v) z d=z

theorem extend_len (a : w.length=k) (b : t.length≤l) :
    (extendTo l t w).length=k+l := by
  simp only [extendTo,List.length_append,List.length_replicate]; omega

theorem inside_graph (h : 3≤n) (x : Fin n) (z : Color) (a : w.length=k) (t : History) :
    Lit x z (k+t.length) (extendTo l t w) ↔ Home n (t++w) := by
  have b : k+t.length=(t++w).length := by rw [List.length_append,a,Nat.add_comm]
  rw [Lit,extendTo,b,trail_prefix x (Nat.le_refl _),turn_prefix x z (Nat.le_refl _)]
  exact returns (by omega) x z _

theorem chart (h : 3≤n) (o : n%2=1) (x : Fin n) (a : w.length=k) (b : t.length≤l) :
    let f := trail x (extendTo l t w)
    Latitude.Minimum (by omega : 2≤n) (k:=k+l)
      (changed f,compiled f (true,true)) ∧
    Needle.Signal (Needle.rings n (k+l)) (Needle.seam (k+l) f) (Needle.tip (k+l) f) := by
  have r := real_pair h o x (extendTo l t w)
  rwa [extend_len a b] at r

def TogetherOn (x : Fin n) (z : Color) (k l : Nat) (w v : History) :=
  ∀ t : History, t.length≤l →
    (Lit x z (k+t.length) (extendTo l t w) ↔ Lit x z (k+t.length) (extendTo l t v))

theorem fixed (h : 3≤n) (x : Fin n) (z : Color) (a : w.length=k) (b : v.length=k) :
    TogetherOn x z k l w v ↔ By n l w v := by
  simp only [TogetherOn,By,inside_graph h x z a,inside_graph h x z b]

end Xinghan.Marked.Recall
