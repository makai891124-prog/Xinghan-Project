import FifteenFrameBin

/-!
在零错报的极限预算下，每处只能问两次。两个方向的局部答卷必有交点，且能在全部位置同时选择交点。仅一问的方向区别由此失效。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

/-- Two nonzero straight lines in this experiment have a common reading.
    A row is a coordinate times a mask after a prescribed possible sign flip. -/
theorem two_meet (a b : Quiet) (r s : Mask)
    (ha : 1≤(r.test a).toNat+(s.test a).toNat)
    (hb : 1≤(r.test b).toNat+(s.test b).toNat) :
    ∃ x y, r.value a x=r.value b y ∧ s.value a x=s.value b y := by
  have z : ∀ (p q u v i j : Bool), 1≤p.toNat+q.toNat → 1≤u.toNat+v.toNat →
    ∃ x y : Bool, (p && (x ^^ i))=(u && (y ^^ i)) ∧
                    (q && (x ^^ j))=(v && (y ^^ j)) := by decide
  obtain ⟨x,y,g,h⟩ := z _ _ _ _ r.rev s.rev ha hb
  exact ⟨x,y,by simp [Mask.value,g],by simp [Mask.value,h]⟩

theorem two_rows (a b : Quiet) (l : List Mask)
    (m : l.length=2) (p : 1≤tallyAt a l) (q : 1≤tallyAt b l) :
    ∃ x y, ∀ u ∈ l, Mask.value a x u=Mask.value b y u := by
  obtain ⟨r,s,rfl⟩ : ∃ r s, l=[r,s] := by
    cases l with
    | nil => simp at m
    | cons r k =>
      cases k with
      | nil => simp at m
      | cons s k =>
        have h : k=[] := by simpa using m
        exact ⟨r,s,by rw [h]⟩
  have h := two_meet a b r s (by simpa [tallyAt] using p) (by simpa [tallyAt] using q)
  obtain ⟨x,y,u,v⟩ := h
  exact ⟨x,y,by simp [u,v]⟩

theorem shared_letter (s : List (Shadow n)) (h : Paid 1 s) (a b : Quiet)
    (k : ∀ i : Fin n, (bin i.val s).length=2) :
    ∃ w v : Word n, ∀ i : Fin n, ∀ u ∈ bin i.val s,
      Mask.value a (w i) u=Mask.value b (v i) u := by
  have t (i : Fin n) := two_rows a b _ (k i) (cover h a i) (cover h b i)
  obtain ⟨w,vw⟩ := Classical.axiomOfChoice t
  obtain ⟨v,vv⟩ := Classical.axiomOfChoice vw
  exact ⟨w,v,vv⟩

theorem clash (s : List (Shadow n)) (a b : Quiet) (w v : Word n)
    (p : ∀ i : Fin n, ∀ u ∈ bin i.val s, Mask.value a (w i) u=Mask.value b (v i) u)
    (q : ∀ f ∈ constants s, f a=f b) :
    difference a w b v s=0 := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    have tail : ∀ i : Fin n, ∀ u ∈ bin i.val s,
        Mask.value a (w i) u=Mask.value b (v i) u := by
      intro i u h
      apply p i u
      cases r with
      | point j m =>
        by_cases e : i.val=j.val
        · rw [bin,ite_eq_left e];exact List.mem_cons_of_mem _ h
        simp [bin,e,h]
      | _ => exact h
    have next := ih tail (fun f e => q f (by cases r <;> simp [constants,e]))
    rw [difference,next,Nat.add_zero,cost_zero]
    cases r with
    | point i m => exact p i m (by simp [bin])
    | bridge => rfl
    | constant g => exact q g (by simp [constants])

theorem one_question (s : List (Quiet → Bool)) (h : s.length≤1) :
    ∃ a b : Quiet, a≠b ∧ ∀ f ∈ s, f a=f b := by
  cases s with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons f s =>
    have z : s=[] := by simpa using h
    subst s
    by_cases u : f 0=f 1
    · exact ⟨0,1,by decide,by simp [u]⟩
    by_cases v : f 0=f 2
    · exact ⟨0,2,by decide,by simp [v]⟩
    have w : f 1=f 2 := by
      generalize f 0=i at *
      generalize f 1=j at *
      generalize f 2=k at *
      cases i <;> cases j <;> cases k <;> first | rfl | contradiction
    exact ⟨1,2,by decide,by simp [w]⟩

end Xinghan.Marked.Contact.Span.Echo.Compass
