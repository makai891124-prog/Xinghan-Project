import FifteenWideRun

/-!
正点行本身若出现相关式，后面打算空出多少张别的盘都不能补救。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {b h : List (List S)} {le : S → S → Bool}

/-- A row relation supported entirely on marked columns obstructs every completion. -/
theorem dependency_zero (n : s.Nodup) (u : used s b) (v : used s h)
    (o : Lit d b) (e : degreeZero s (b.flatten::(b++h)) d) :
    doubled s (b.flatten::(b++h)) d = 0 := by
  induction b generalizing h with
  | nil =>
    rw [doubled,show gates (List.flatten ([] : List (List S))::([]++h)) = fun _ => 0 by
      funext c; simp [gates,wire,zero_mul],read_zero]
  | cons k b ih =>
    have j := rest_used u
    have w := here_used u
    have y := front_used w (use_parts j v)
    have a := square_dark n y (o _ List.mem_cons_self) (by simpa [degreeZero] using e)
    have z := ih j (front_used w v) (fun _ m => o _ (List.mem_cons_of_mem _ m))
      (by simp [degreeZero] at e ⊢; omega)
    rw [List.flatten_cons,List.cons_append,row_sum,a,zero_add,
      row_perm _ _ ((List.perm_cons_append_cons k (List.Perm.refl (b++h))).cons _),z]

theorem forbidden (c : Clean ls) (a : reduce k ls = some gs)
    (w : same le gs (b.flatten::(b++h)) = true) (u : used s b) (v : used (t++s) h) :
    ¬∃ d, Available (k++t) s ls d := by
  rintro ⟨d,z,o,n,i,e,p⟩
  rw [List.append_assoc] at n i e p
  have z' : ∀ j ∈ k, d j = 0 := fun _ m => z _ (List.mem_append_left _ m)
  have len := (reduced c i a).2.2
  rw [same_length w] at len
  have g : degreeZero (t++s) (b.flatten::(b++h)) d := by
    rw [degreeZero,Twig.dots_append,Twig.dots_zero z',List.length_append] at e
    rw [degreeZero]
    omega
  have no := dependency_zero (List.pairwise_append.mp n).2.1 (keep u t) v
    (lit_of u (fun j r => (o j r).1)) g
  rw [prefix_value c i a z' e,same_value w,no] at p
  exact one_nz p.symm


def blocked (le : S → S → Bool) (k t s : List S) (ls b h : List (List S)) :=
  checkRows (k++t++s) ls && checkRows s b && checkRows (t++s) h &&
    match reduce k ls with
    | none => false
    | some r => same le r (b.flatten::(b++h))

theorem blocked_no (i : blocked le k t s ls b h = true) :
    ¬∃ d, Available (k++t) s ls d := by
  simp only [blocked,Bool.and_eq_true,checkRows_iff] at i
  obtain ⟨⟨⟨⟨c,_⟩,⟨_,u⟩⟩,⟨_,v⟩⟩,y⟩ := i
  cases a : reduce k ls with
  | none => rw [a] at y; contradiction
  | some r =>
    rw [a] at y
    exact forbidden (le := le) c a y u v

end Xinghan.Marked.Wide
