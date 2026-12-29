import FifteenPortsLinear

/-!
只用三字母词长计数证明独立读数不能多于输入数。这一步用于证明上界，构造时不用生成词表。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}

theorem room {T : Type} {u w : List T} (h : u.Nodup) (j : u⊆w) :
    u.length ≤ w.length := by
  induction u generalizing w with
  | nil => simp
  | cons a u ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (j List.mem_cons_self)
    obtain ⟨x,y⟩ := List.nodup_cons.mp h
    have g : u ⊆ l ++ r := by
      intro v m
      have p := j (List.mem_cons_of_mem _ m)
      simp only [List.mem_append,List.mem_cons] at *
      rcases p with z|z|z
      · exact Or.inl z
      · exact (x (z ▸ m)).elim
      · exact Or.inr z
    have k := ih y g
    simp only [List.length_cons,List.length_append] at *
    omega

def words : Nat → List (List P)
  | 0 => [[]]
  | n+1 => (words n).map (.z :: ·) ++
      ((words n).map (.a :: ·) ++ (words n).map (.b :: ·))

theorem word_length (n : Nat) : (words n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

theorem word_size (n : Nat) : ∀ z∈words n,z.length=n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro z m
    simp only [words,List.mem_append,List.mem_map] at m
    rcases m with ⟨u,a,rfl⟩ | ⟨u,a,rfl⟩ | ⟨u,a,rfl⟩ <;> rw [List.length_cons,ih u a]

theorem word_unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have nd (i : P) : ((words n).map (i :: ·)).Nodup := by
      apply nd_image _ _ ih
      simp
    rw [words]
    refine List.nodup_append.mpr ⟨nd .z,List.nodup_append.mpr ⟨nd .a,nd .b,?_⟩,?_⟩
    · intro a ha b hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
      simp
    · intro a ha b hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_append,List.mem_map] at hb
      rcases hb with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp

variable [DecidableEq E]

def rows : List E → List (E → P)
  | [] => [bare]
  | a::l => (rows l).map (put a .z) ++
      ((rows l).map (put a .a) ++ (rows l).map (put a .b))

theorem row_length (s : List E) : (rows s).length = 3^s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [rows,List.length_append,List.length_cons,List.length_map,ih,Nat.pow_succ]
    omega

theorem row_covers (s : List E) (x : E → P) : ∃ y∈rows s,∀ a∈s,x a=y a := by
  induction s with
  | nil => exact ⟨bare,by simp [rows],by simp⟩
  | cons a s ih =>
    obtain ⟨y,m,h⟩ := ih
    refine ⟨put a (x a) y,?_,?_⟩
    · simp only [rows,List.mem_append]
      cases x a
      · exact .inl (List.mem_map_of_mem m)
      · exact .inr (.inl (List.mem_map_of_mem m))
      · exact .inr (.inr (List.mem_map_of_mem m))
    · intro b u
      by_cases t : b=a
      · rw [t,put_at]
      · rw [put_off t,h _ ((List.mem_cons.mp u).resolve_left t)]

theorem dimensions (p : Basis s L) : L.length≤s.length := by
  have h : words L.length ⊆ (rows s).map (code L) := by
    intro w m
    obtain ⟨x,rfl⟩ := p.1 w (word_size _ _ m)
    obtain ⟨y,t,g⟩ := row_covers s x
    refine List.mem_map.mpr ⟨y,t,?_⟩
    apply List.map_congr_left
    intro r u
    exact ((p.2 _ u).2 _ _ g).symm
  have r := room (word_unique _) h
  rw [word_length,List.length_map,row_length] at r
  exact Nat.le_of_not_gt (fun a => (Nat.not_lt_of_ge r) (Nat.pow_lt_pow_right (by decide) a))

end Xinghan.Marked.Ports
