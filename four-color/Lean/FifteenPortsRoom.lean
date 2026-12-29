import FifteenPortsSides

/-!
若若干三值读数能区分每一种边表，读数个数必须达到边数。这里用三字母词的单射给出下界。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

theorem listed (w : List P) : w∈words w.length := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons i t ih =>
    rw [List.length_cons,words]
    simp only [List.mem_append]
    cases i
    · exact .inl (List.mem_map_of_mem ih)
    · exact .inr (.inl (List.mem_map_of_mem ih))
    · exact .inr (.inr (List.mem_map_of_mem ih))

theorem code_word (L : List (Form E)) (x : E → P) : code L x∈words L.length := by
  simpa [code] using listed (code L x)

variable [DecidableEq E]

def loadRow : List E → List P → (E → P)
  | a::s,i::u => put a i (loadRow s u)
  | _,_ => bare

theorem unload (t : s.Nodup) (w : List P) (k : w.length=s.length) :
    s.map (loadRow s w)=w := by
  induction s generalizing w with
  | nil =>
    have z := List.eq_nil_of_length_eq_zero k
    rw [z]; rfl
  | cons a s ih =>
    cases w with
    | nil => simp at k
    | cons i w =>
      obtain ⟨q,u⟩ := List.nodup_cons.mp t
      rw [loadRow,List.map_cons,put_at]
      have p : s.map (put a i (loadRow s w))=s.map (loadRow s w) := by
        apply List.map_congr_left
        intro b m
        apply put_off
        intro t
        exact q (t ▸ m)
      rw [p,ih u w (Nat.succ.inj k)]

theorem min_size (t : s.Nodup) (p : ∀ x y,code L x=code L y → ∀ e∈s,x e=y e) :
    s.length≤L.length := by
  let f : List P → List P := fun w => code L (loadRow s w)
  have w : ((words s.length).map f).Nodup := by
    apply nd_image _ _ (word_unique _)
    intro a m b n h
    have z := List.map_congr_left (p _ _ h)
    rw [unload t a (word_size _ _ m),unload t b (word_size _ _ n)] at z
    exact z
  have g : (words s.length).map f ⊆ words L.length := by
    intro a m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact code_word _ _
  have k := room w g
  rw [List.length_map,word_length,word_length] at k
  exact Nat.le_of_not_gt (fun a => (Nat.not_lt_of_ge k) (Nat.pow_lt_pow_right (by decide) a))

omit [DecidableEq E] in
theorem diff_silent (a : Linear h) (b : h x=h y) : h (diff x y)=.z := by
  have d : diff x y=mix y x .b := rfl
  rw [d,a,b,btimes,pn]

end Xinghan.Marked.Ports
