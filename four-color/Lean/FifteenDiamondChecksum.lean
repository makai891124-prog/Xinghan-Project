import FifteenDiamondCode

/-!
补入最后一个端口使总数模三为零。任意合法编码都会点亮，
从点表上也能重新取回同一份编码。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

theorem same_charge {E : Type} {l : List E} {d c : E → P}
    (t : ∀ e∈l, d e = c e) : charge l d = charge l c := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [charge,charge,t i List.mem_cons_self,ih (fun e m => t e (List.mem_cons_of_mem _ m))]

theorem single_change {E : Type} {l : List E} {d c : E → P}
    {e : E} (u : l.Nodup) (m : e∈l) (t : ∀ i∈l, i≠e → d i = c i) :
    charge l d + c e = charge l c + d e := by
  induction l with
  | nil => cases m
  | cons i l ih =>
    obtain ⟨n,v⟩ := List.nodup_cons.mp u
    rw [charge,charge]
    rcases List.mem_cons.mp m with rfl|h
    · have eq : charge l d = charge l c := by
        apply same_charge
        intro j a
        exact t _ (List.mem_cons_of_mem _ a) (fun p => n (p ▸ a))
      rw [eq,assocp,addp (charge l c),← assocp,addp (d e),assocp,addp (d e),← assocp]
    · have ne : i≠e := fun k => n (k.symm ▸ h)
      rw [t _ List.mem_cons_self ne,assocp,ih v h (fun j v => t j (List.mem_cons_of_mem _ v)),
        ← assocp]

theorem checks (w : Code n) : charge (roster (n+1)) (encode w) = .z := by
  have t := single_change (d:=encode w) (c:=partialMark w) (e:=(0,port))
      (roster_nd (n+1)) ((roster_mem ..).mpr (Nat.zero_lt_succ _))
      (fun i _ h => put_off h _ _)
  rw [partial_empty,zp,show encode w (0,port) = -charge (roster (n+1)) (partialMark w)
      from put_at _ _ _,pn] at t
  exact t

theorem valid (w : Code n) : score (ring n) (encode w) = 1 := by
  rw [signal _ _ (clean_code w),checks,ite_eq_left rfl]

theorem recover (w : Code n) : decode n (encode w) = w := by
  have rv : (fun i : Fin (n+1) => decide (turnSum i.val (encode w) = .a)) = w.clockwise := by
    funext i
    rw [at_block w i]
    cases w.clockwise i <;> rfl
  have pv : (fun i : Fin n => encode w (i.val+1,port)) = w.wire := by
    funext i
    simp [encode,put,partialMark,i.isLt]
  have f : ∀ i : Fin (n+1), i.val<n+1 := fun i => i.isLt
  unfold decode
  rw [rv,pv]
  simp [encode,put,partialMark,f]

end Xinghan.Marked.Diamond
