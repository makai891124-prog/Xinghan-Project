import FifteenPathLocate

/-!
按分给各组的容量表复核。相同则把断点的下界前移，不同则所有错误额度都用完。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {o : Order s} {c : Spent n} {z : Reads} {i j k t : Nat}

def advance (a : Nat → Nat) (i k : Nat) (j : Nat) := if i=j then k else a j

theorem agrees {a : Nat → Nat} (h : rest o z a c) (r : k≤size s i) :
    rest o z (advance a i k) (step c (readOne o i k) (predict z i k)) := by
  intro w m
  rcases h w (by unfold step at m;omega) with g|⟨p,j,f,l,d,v⟩
  · exact Or.inl g
  obtain ⟨p',w'⟩ := single p m
  refine Or.inr ⟨p',j,f,?_,d,v⟩
  by_cases e : i=j
  · subst j
    have x := v i k r
    simp [w'] at x
    simpa [advance] using x
  simpa [advance,e] using l

theorem differs {a : Nat → Nat} {b : Bool} (h : rest o z a c)
    (r : k≤size s i) (u : a i≤k) (d : b≠predict z i k) :
    band o z i k (a i) (k+1) (step c (readOne o i k) b) := by
  intro w m
  rcases h w (by unfold step at m;omega) with g|⟨p,j,f,l,p',v⟩
  · have x : step c (readOne o i k) b w=c w+1 := by
      simp [step,readHere,g i k r,Ne.symm d]
    exact ⟨by omega,k,u,by omega,Or.inl ⟨rfl,g⟩⟩
  obtain ⟨y,w'⟩ := single p m
  have x := v i k r
  have e : i=j ∧ f<k := by
    by_cases p : i=j ∧ f<k
    · exact p
    simp [p,w'] at x
    exact (d x).elim
  obtain ⟨rfl,a'⟩ := e
  exact ⟨y,f,l,by omega,Or.inr ⟨a',v⟩⟩

def fits (s : Blocks n) (a : Nat → Nat) (l : List Nat) :=
  ∀ j, a j≤size s j ∧ size s j≤a j+grant l j

theorem follow {a l} (h : rest o z a c) (r : fits s a l) :
    Walk o l.length c := by
  induction l generalizing c a with
  | nil =>
    have g (w : Word n) (m : c w≤1) : quiet o z w := by
      rcases h w m with d|⟨_,i,p,u,v,_⟩
      · exact d
      have k := r i
      simp [grant] at k
      omega
    exact Walk.done (fun x y u v => one_quiet (g x u) (g y v))
  | cons i l ih =>
    let m := min (size s i) (a i + (2^l.length-1))
    have ri := r i
    have p := pow_enough l.length
    have u : m≤size s i := by unfold m;omega
    have z' : a i≤m := by unfold m;omega
    rw [List.length_cons]
    apply askHere u
    intro b
    by_cases v : b=predict z i m
    · subst b
      apply ih (agrees h u)
      intro j
      have g := r j
      by_cases e : i=j
      · subst j
        simp [advance,grant] at g ⊢
        unfold m;omega
      simpa [grant,advance,e] using g
    exact locate (differs h u z' v) u (Nat.le_refl _) (by unfold m;omega)

end Xinghan.Marked.Contact.Span.Echo.Local
