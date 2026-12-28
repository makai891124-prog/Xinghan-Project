import FifteenSpanQuestion

/-!
把一条真话路径和每一处只改一位的路径比较。同一个问题只能给其中一个竞争者增加一笔费用。
-/
namespace Xinghan.Marked.Contact.Span
open Q

variable {n : Nat} {x : Word n} {e t : Nat} {c : Cost n}
def debt (x : Word n) (c : Cost n) : List (Fin n) → Nat
  | [] => 0
  | i::l => c (flip x i) + debt x c l

theorem empty_cost (L : List (Fin n)) : debt x (fun _ => 0) L = 0 := by
  induction L <;> simp_all [debt]

theorem add_bill (x : Word n) (c : Cost n) (q : Query n) (b : Bool) (l : List (Fin n)) :
    debt x (after c q b) l = debt x c l + debt x (bill q b) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [debt,debt,debt,ih,after]
    omega

theorem costs_nothing (l : List (Fin n)) (q : Query n) (x : Word n)
    (h : ∀ i ∈ l, sees q x = sees q (flip x i)) :
    debt x (bill q (sees q x)) l=0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [debt,ih (fun j m => h j (by simp [m]))]
    simp [bill,h i (by simp)]

theorem at_most_one (l : List (Fin n)) (nd : l.Nodup) (q : Query n) (x : Word n) :
    debt x (bill q (sees q x)) l ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    rw [debt]
    by_cases eq : sees q x = sees q (flip x i)
    · simpa [bill,eq] using ih nd.2
    have h : Focus (sees q) := test _ _
    have z (j) (m : j ∈ l) : sees q x = sees q (flip x j) := by
      by_cases r : sees q x = sees q (flip x j)
      · exact r
      exact (nd.1 ((h x i j eq r).symm ▸ m)).elim
    rw [costs_nothing l q x z]
    simp [bill,Ne.symm eq]

theorem payoff (l : List (Fin n)) (x : Word n) (c : Cost n)
    (h : ∀ i ∈ l, e < c (flip x i)) : l.length*(e+1) ≤ debt x c l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,debt]
    have := h i (by simp)
    have := ih (fun j m => h j (by simp [m]))
    omega

theorem match_last {p} (s : Learn e p c t) (x y : Word n)
    (u : p x) (v : p y) (a : c x+t ≤ e) (b : c y ≤ e) : x=y := by
  induction s with
  | done stop => exact stop x y u v (by omega) b
  | ask q _ ih =>
    apply ih (sees q y)
    · unfold after bill
      split <;> omega
    simpa [after,bill] using b

theorem pressure {p} (s : Learn e p c t) (L : List (Fin n)) (nd : L.Nodup)
    (hx : p x) (free : ∀ i ∈ L, p (flip x i)) (clean : c x=0) :
    L.length*(e+1) ≤ (t-e) + debt x c L := by
  induction s with
  | done stop =>
    have d := payoff (e:=e) L x _ fun i m => Nat.lt_of_not_ge fun h =>
      neighboring x i (stop _ _ hx (free i m) (by omega) h)
    omega
  | @ask c t q step ih =>
    by_cases short : t+1 ≤ e
    · have d := payoff (e:=e) L x c fun i m => Nat.lt_of_not_ge fun h =>
        neighboring x i (match_last (Learn.ask q step) _ _ hx (free i m) (by omega) h)
      omega
    have d := ih (sees q x) (by simp [after,bill,clean])
    rw [add_bill] at d
    have m := at_most_one L nd q x
    omega


theorem lower {L : List (Fin n)} {base : Word n} (s : Learnable L base e t)
    (nd : L.Nodup) (pos : L ≠ []) : L.length*(e+1)+e ≤ t := by
  have p (i : Fin n) (hi : i ∈ L) : Allowed L base (flip base i) := by
    intro j hj
    have ne : j ≠ i := by intro z;exact hj (z.symm ▸ hi)
    simp [flip,ne]
  have bound := pressure s L nd (fun _ _ => rfl) p rfl
  rw [empty_cost] at bound
  have positive : 0 < L.length*(e+1) := Nat.mul_pos (List.length_pos_iff.mpr pos) (by omega)
  omega

end Xinghan.Marked.Contact.Span
