import FifteenPathCut

/-!
预排下界。若有一处相邻比较只问至多 e 次，从这里切开。两段各算一次，只会多算至多 e。若每处至少 e+1 次，整段翻转还要求 2e+1 个单点。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {l k r e : Nat} {s : List Link}

theorem inside_many (a : l<r) (g : ∀ k, l<k → k<r → e<bill (atGap k) s) :
    (r-l-1)*(e+1) ≤ bill (inside l r) s := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : l<r
    · rw [add_gap h,show r+1-l-1=(r-l-1)+1 by omega,Nat.succ_mul]
      exact Nat.add_le_add (ih h (fun i u b => g i u (by omega))) (g r h (by omega))
    rw [show r+1-l-1=0 by omega,Nat.zero_mul];omega

theorem long_bill (ordered : line s) (good : separation n e s)
    (a : l<r) (b : r≤n) : (r-l)*(e+1)+e ≤ bill (touch l r) s := by
  induction length : r-l using Nat.strongRecOn generalizing l r with
  | ind t ih =>
    by_cases light : ∃ k, l<k ∧ k<r ∧ bill (atGap k) s≤e
    · obtain ⟨k,u,v,d⟩ := light
      have x := ih (k-l) (by omega) u (by omega) rfl
      have y := ih (r-k) (by omega) v b rfl
      have z := add_bill u v ordered
      rw [show t=k-l+(r-k) by omega,Nat.add_mul]
      omega
    have h := inside_many (e:=e) (s:=s) a
      (fun k u v => Nat.lt_of_not_ge (fun w => light ⟨k,u,v,w⟩))
    have y := good _ (piece_high a b)
    have z := divide (l:=l) b s
    rw [show t=r-l-1+1 by omega,Nat.succ_mul]
    omega

theorem lower (a : 0<n) (ordered : line s) (good : unique_read n e s) :
    n*(e+1)+e ≤ s.length := by
  have u := long_bill ordered ((distance_iff e s).mp good) a (Nat.le_refl n)
  simpa using Nat.le_trans u (bill_limit 0 n s)

end Xinghan.Marked.Contact.Span.Echo.Local
