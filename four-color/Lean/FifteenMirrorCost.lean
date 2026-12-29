import FifteenMirrorTree

/-!
每一种记录各问一遍。若同一套决策树要认出表中所有不同的名字，任一非负整数 k 都给出一个总提问次数的下界。
-/
namespace Xinghan.Marked.Mirror

variable {T U V : Tree} {L : List Mark} {q : Mark}

def Used (T : Tree) (L : List Mark) := ∀ d ∈ L, reply T d=d

def left (q : Mark) (L : List Mark) := L.filter fun d => query d q
def right (q : Mark) (L : List Mark) := L.filter fun d => !query d q

def calls : Tree → Mark → Nat
  | .leaf _, _ => 0
  | .ask e u v, d => (if query d e then calls u d else calls v d)+1

def cost (T : Tree) (L : List Mark) := (L.map (calls T)).sum

theorem length_split (q : Mark) (L : List Mark) :
    (left q L).length+(right q L).length=L.length := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    cases h : query d q <;> simp [left,right,h] at * <;> omega

theorem bill (U V : Tree) (q : Mark) (L : List Mark) :
    cost (.ask q U V) L=L.length+cost U (left q L)+cost V (right q L) := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    cases h : query d q <;> simp [cost,calls,left,right,h] at * <;> omega

theorem yes_used (h : Used (.ask q U V) L) : Used U (left q L) := by
  intro d hx
  obtain ⟨t,u⟩ := List.mem_filter.mp hx
  simpa [reply,u] using h d t

theorem no_used (h : Used (.ask q U V) L) : Used V (right q L) := by
  intro d hx
  obtain ⟨t,u⟩ := List.mem_filter.mp hx
  change (!query d q)=true at u
  have v : query d q=false := by simpa using u
  simpa [reply,v] using h d t

theorem small {d : Mark} (a : L.Nodup) (h : Used (.leaf d) L) : L.length≤1 := by
  have e : L⊆[d] := fun x t => List.mem_singleton.mpr (h _ t).symm
  exact a.length_le_of_subset e

theorem rate (T : Tree) (n : L.Nodup) (h : Used T L) (k : Nat) :
    (k+1)*L.length ≤ cost T L + 2^k := by
  induction T generalizing L k with
  | leaf d =>
    have u := Nat.mul_le_mul_left (k+1) (small n h)
    have v : k+1≤2^k := Nat.lt_two_pow_self
    omega
  | ask q u v l r =>
    rw [bill]
    cases k with
    | zero => simp;omega
    | succ k =>
      have x := l (n.filter _) (yes_used h) k
      have y := r (n.filter _) (no_used h) k
      have z : (k+1)*L.length=(k+1)*(left q L).length+(k+1)*(right q L).length := by
        rw [←Nat.mul_add,length_split]
      rw [Nat.pow_succ,Nat.succ_mul (k+1)]
      unfold left right at z ⊢
      omega

end Xinghan.Marked.Mirror
