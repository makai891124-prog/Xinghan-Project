import FifteenSpanLearn

/-!
预排的两点试读在 m 个未知位置上需 m(2e+1) 问。先逐一比较只改一位的竞争者，再用距离总和的界。
-/
namespace Xinghan.Marked.Contact.Span
open Q

variable {n : Nat}

def dif (x y : Word n) : List (Query n) → Nat
  | [] => 0
  | q::s => bill q (sees q x) y + dif x y s

def loss (x : Word n) : List (Query n) → List Bool → Nat
  | q::s,b::l => bill q b x + loss x s l
  | _,_ => 0

def Decodes (L : List (Fin n)) (base : Word n) (e : Nat) (s : List (Query n)) :=
  ∀ x y r, Allowed L base x → Allowed L base y → r.length=s.length →
    loss x s r ≤ e → loss y s r ≤ e → x=y

theorem gap {x y : Word n} {s r} (h : List.length r=List.length s) :
    dif x y s ≤ loss x s r + loss y s r := by
  induction s generalizing r with
  | nil => simp [dif]
  | cons q s ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have u := ih (r:=r) (by simpa using h)
      have g : bill q (sees q x) y ≤ bill q b x + bill q b y := by
        unfold bill
        cases b <;> cases sees q x <;> cases sees q y <;> decide
      simp only [dif,loss]
      omega

theorem clash {x y : Word n} {s i j} (h : dif x y s ≤ i+j) :
    ∃ r : List Bool, r.length=s.length ∧ loss x s r ≤ i ∧ loss y s r ≤ j := by
  induction s generalizing i j with
  | nil => exact ⟨[],rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons q s ih =>
    rw [dif] at h
    by_cases u : sees q y = sees q x
    · obtain ⟨r,z,a,b⟩ := ih (i:=i) (j:=j) (by omega)
      exact ⟨sees q x::r,by simp [z],by simpa [loss,bill] using a,by simpa [loss,bill,u] using b⟩
    have f : bill q (sees q x) y = 1 := by simp [bill,u]
    by_cases p : 0 < j
    · obtain ⟨r,z,a,b⟩ := ih (i:=i) (j:=j-1) (by omega)
      exact ⟨sees q x::r,by simp [z],by simpa [loss,bill] using a,by rw [loss,f];omega⟩
    obtain ⟨r,z,a,b⟩ := ih (i:=i-1) (j:=j) (by omega)
    exact ⟨sees q y::r,by simp [z],by simp [loss,bill,Ne.symm u];omega,
      by simpa [loss,bill] using b⟩

theorem total_distance (x : Word n) (s : List (Query n)) (L : List (Fin n))
    (nd : L.Nodup) : debt x (fun y => dif x y s) L ≤ s.length := by
  induction s with
  | nil => simp [dif,empty_cost]
  | cons q s ih =>
    have eq : (fun y => dif x y (q::s)) = after (fun y => dif x y s) q (sees q x) := by
      funext y
      rw [dif,after,Nat.add_comm]
    have m := at_most_one L nd q x
    rw [eq,add_bill,List.length_cons]
    omega

theorem fixed_bound {L : List (Fin n)} {base : Word n} {s e}
    (nd : L.Nodup) (h : Decodes L base e s) : L.length*(2*e+1) ≤ s.length := by
  apply Nat.le_trans _ (total_distance base s L nd)
  apply payoff
  intro i m
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨r,l,v,w⟩ := clash (x:=base) (y:=flip base i) (s:=s) (i:=e) (j:=e) (by omega)
  apply neighboring base i
  refine h _ _ _ (fun _ _ => rfl) ?_ l v w
  intro j hj
  have ne : j ≠ i := fun t => hj (t.symm ▸ m)
  simp [flip,ne]


def batch (L : List (Fin n)) (k : Nat) : List (Query n) :=
  L.flatMap fun i => List.replicate k (probe i)

theorem batch_length (L : List (Fin n)) (k : Nat) : (batch L k).length=L.length*k := by
  induction L with
  | nil => simp [batch]
  | cons i L ih =>
    rw [show batch (i::L) k = List.replicate k (probe i) ++ batch L k by rfl,
      List.length_append,ih,List.length_replicate,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem joined (x y : Word n) (s t : List (Query n)) : dif x y (s++t)=dif x y s+dif x y t := by
  induction s with
  | nil => simp [dif]
  | cons q s ih => simp [dif,ih,Nat.add_assoc]

theorem block_gap {x y : Word n} {i} (ne : x i ≠ y i) (k : Nat) :
    dif x y (List.replicate k (probe i))=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,dif,bill,reads,Ne.symm ne,ih,Nat.add_comm]

theorem batches {x y : Word n} {i L} (ne : x i ≠ y i) (m : i ∈ (L : List (Fin n))) (k : Nat) :
    k ≤ dif x y (batch L k) := by
  induction L with
  | nil => simp at m
  | cons j L ih =>
    rw [show batch (j::L) k = List.replicate k (probe j) ++ batch L k by rfl,joined]
    rcases List.mem_cons.mp m with rfl|m
    · rw [block_gap ne];omega
    exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

theorem fixed_time {L : List (Fin n)} (nd : L.Nodup) (base : Word n) (e t : Nat) :
    (∃ s, Decodes L base e s ∧ s.length ≤ t) ↔ L.length*(2*e+1) ≤ t := by
  constructor
  · rintro ⟨s,f,l⟩
    exact Nat.le_trans (fixed_bound nd f) l
  intro m
  refine ⟨batch L (2*e+1),?_,by rwa [batch_length]⟩
  intro x y r u v len a b
  have cap := gap (x:=x) (y:=y) len
  funext i
  by_cases h : i ∈ L
  · by_cases ne : x i=y i
    · exact ne
    have := batches ne h (2*e+1)
    omega
  exact (u i h).trans (v i h).symm

end Xinghan.Marked.Contact.Span
