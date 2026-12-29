import FifteenPortsRoom

/-!
保留一条边的值、足够多的三边之和与入选转向，就能辨认原来的每一个边值。这给出了与上界相配的读数下界。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

def Certifies (T f : List (Star E)) :=
  ∀ x,silent (T.map total) x → silent (f.map total) x

theorem quiet_lump (q : silent (A.map total) x) : lump A x=.z := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    rw [lump_cons,q (total v) List.mem_cons_self, pz]
    exact ih (fun _ m => q _ (List.mem_cons_of_mem _ m))

theorem save_one (b : Banks f) (m : f≠[]) :
    ∃ T : List (Star E),T.length+1=f.length ∧ Certifies T f := by
  obtain ⟨U,V,p,_,_,q⟩ := b
  have t : U≠[] := by
    intro h
    have g := q.length_eq
    rw [triples,triples,h,List.length_nil] at g
    have v : V=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [v,h,List.nil_append] at p
    exact m p.eq_nil
  obtain ⟨v,A,rfl⟩ := List.exists_cons_of_ne_nil t
  refine ⟨A++V,p.length_eq.symm,?_⟩
  intro x h
  have u : lump A x=.z := quiet_lump (by
    intro r k; apply h; rw [List.map_append]; exact List.mem_append.mpr (.inl k))
  have w : lump V x=.z := quiet_lump (by
    intro r k; apply h; rw [List.map_append]; exact List.mem_append.mpr (.inr k))
  have sv : lump (v::A) x=lump V x := charge_perm x q
  rw [lump_cons,u,zp,w] at sv
  intro r y
  have z := (p.map total).mem_iff.mp y
  rcases List.mem_cons.mp z with rfl|k
  · exact sv
  · exact h _ k

variable [DecidableEq E]

def transcript (a : E) (T A : List (Star E)) : List (Form E) :=
  (fun x => x a)::(A.map turn ++ T.map total)

theorem all_back (c : Joined f) (a : e∈edges f) (q : Certifies A f)
    (j : Tracks f B (f.map total)) (x y : E → P)
    (t : code (transcript e A B) x=code (transcript e A B) y) :
    ∀ u∈names f,x u=y u := by
  have u (h : Form E) (m : h∈transcript e A B) : h x=h y :=
    List.map_inj_left.mp t _ m
  have z : diff x y e=.z := by
    rw [diff, cancelp]
    exact (u (fun x => x e) List.mem_cons_self).symm
  have r : silent (f.map total) (diff x y) := by
    apply q
    intro h m
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
    exact diff_silent (linear_total _) (u _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_map_of_mem h)))))
  have s : Observer B (diff x y) := by
    intro v h
    exact diff_silent (linear_turn _) (u _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inl (List.mem_map_of_mem h)))))
  have k : ∀ v∈f,flatAt v (diff x y) := by
    intro v h
    have w := j _ r s v h
    rw [turn,cancelp] at w
    exact zero_angle (r _ (List.mem_map_of_mem h)) w
  intro b g
  have eq := (c _ k b (in_names.mp g) e a).trans z
  rw [diff,cancelp] at eq
  exact eq.symm

theorem at_least (c : Joined f) (a : e∈edges f) (q : Certifies A f)
    (j : Tracks f B (f.map total)) :
    (names f).length ≤ B.length + A.length + 1 := by
  have u := min_size (names_nodup f) (all_back c a q j)
  simpa [transcript] using u

end Xinghan.Marked.Ports
