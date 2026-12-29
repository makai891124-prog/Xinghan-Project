import FifteenTwigExact

/-!
一个方向一颗三价星。两端用同一根横档，另两根线沿圆盘轮缘。
局部颜色核对甚至不读取轮缘的循环次序，平面实现须另外检查。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

theorem mem_row :
    [y,z] ∈ edges g (x::s) ↔ (y = x ∧ z ∈ near g x s) ∨ [y,z] ∈ edges g s := by
  simp [edges,surround,tips]
  rw [and_comm,eq_comm (a := x)]

theorem one_way (h : Simple g) (i : x ∈ s) (j : y ∈ s) (e : g x y) :
    [x,y] ∈ edges g s ∨ [y,x] ∈ edges g s := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [mem_row,mem_row]
    rcases List.mem_cons.mp i with rfl|it
    · exact .inl (.inl ⟨rfl,near_mem.mpr ⟨(List.mem_cons.mp j).resolve_left
        (Ne.symm (h.diff e)),e⟩⟩)
    rcases List.mem_cons.mp j with rfl|jt
    · exact .inr (.inl ⟨rfl,near_mem.mpr ⟨it,h.rev e⟩⟩)
    rcases ih it jt with l|l
    · exact .inl (.inr l)
    exact .inr (.inr l)

theorem first_mem (m : [x,y] ∈ edges g s) : x ∈ s :=
  edges_used _ _ _ m _ List.mem_cons_self

theorem exclusive (n : s.Nodup) (a : [x,y] ∈ edges g s) (b : [y,x] ∈ edges g s) :
    False := by
  induction s with
  | nil => simp [edges] at a
  | cons p s ih =>
    obtain ⟨k,l⟩ := List.nodup_cons.mp n
    rcases mem_row.mp a with ⟨rfl,j⟩|a'
    · rcases mem_row.mp b with ⟨rfl,_⟩|b'
      · exact k (near_mem.mp j).1
      exact k (edges_used _ _ _ b' x (by simp))
    rcases mem_row.mp b with ⟨rfl,_⟩|b'
    · exact k (edges_used _ _ _ a' y (by simp))
    exact ih l a' b'

abbrev Side (S : Type) := Sum (List S) (S × S)

def label : Side S → List S
  | .inl l => l
  | .inr (a,_) => [a]

variable [DecidableEq S]

def rung (g : S → S → Bool) (s : List S) (a b : S) : Side S :=
  if [a,b] ∈ edges g s then .inl [a,b] else .inl [b,a]

theorem same_rung (h : Simple g) (n : s.Nodup) (i : x ∈ s) (j : y ∈ s) (e : g x y) :
    rung g s x y = rung g s y x := by
  unfold rung
  by_cases p : [x,y] ∈ edges g s
  · rw [ite_eq_left p,ite_eq_right (exclusive n p)]
  rw [ite_eq_right p,ite_eq_left ((one_way h i j e).resolve_left p)]

def dart (g : S → S → Bool) (s : List S) (prev : S → S → S) (a b : S) :
    Star (Side S) := (rung g s a b,.inr (a,b),.inr (b,prev b a))

def expanded (g : S → S → Bool) (s : List S) (prev : S → S → S) :=
  s.flatMap fun a => (near g a s).map (dart g s prev a)

theorem fits_darts (h : Simple g) (s : List S) (prev : S → S → S) :
    fits (expanded g s prev) label (edges g s) = true := by
  apply List.all_eq_true.mpr
  intro v i
  obtain ⟨a,j,k⟩ := List.mem_flatMap.mp i
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp k
  obtain ⟨l,e⟩ := near_mem.mp m
  have d := h.diff e
  have q := Ne.symm d
  by_cases t : [a,b] ∈ edges g s
  · simp [dart,rung,t,label,usable,cancelSeeds,toggleSeed,d,q]
  have f := (one_way h j l e).resolve_left t
  simp [dart,rung,t,f,label,usable,cancelSeeds,toggleSeed,d]

theorem expanded_live (h : Simple g) (n : s.Nodup) (thin : Thin g s)
    (clear : Clear g s) :
    ∃ d, LiveFilm s (edges g s) d ∧ (∀ i ∈ s, d i ≤ 2) ∧
      ∃ c, ∀ prev : S → S → S, Proper (expanded g s prev) c := by
  obtain ⟨d,l,m,_⟩ := possible h n thin clear
  obtain ⟨c,e⟩ := nonzero_gates _ _ d (by rw [l.2.2.2]; exact one_nz)
  exact ⟨d,l,m,_,fun prev => fits_proper (fits_darts h s prev) e⟩

end Xinghan.Marked.Twig
