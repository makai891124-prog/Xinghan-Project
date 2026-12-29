import FifteenPetal

/-!
辅助图的顶点是圆盘变量。边为只含两个变量的拉链因子。
树按生长的逆序存放，每个新顶点只有一个旧邻居。
-/
namespace Xinghan.Marked.Twig

variable {S : Type} {g : S → S → Bool} {x y z p : S} {t v s r : List S}

structure Simple (g : S → S → Bool) : Prop where
  sym : ∀ a b, g a b = g b a
  loop : ∀ a, g a a = false

def near (g : S → S → Bool) (x : S) (s : List S) := s.filter (g x)

def Thin (g : S → S → Bool) (s : List S) := ∀ a ∈ s, (near g a s).length ≤ 3

def Cubic (g : S → S → Bool) (s : List S) := ∀ a ∈ s, (near g a s).length = 3

def Clear (g : S → S → Bool) (s : List S) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
    g a b → g a c → g a d → g b c → g b d → g c d → False

inductive Sapling (g : S → S → Bool) : List S → Prop where
  | root (a) : Sapling g [a]
  | add {a l} (old : Sapling g l) (fresh : a ∉ l)
      (back : (near g a l).length = 1) : Sapling g (a::l)

def Catch (g : S → S → Bool) (s : List S) :=
  ∃ a ∈ s, ∃ t : List S, t ⊆ s ∧ Sapling g t ∧ a ∉ t ∧ (near g a t).length = 3

theorem Simple.rev (h : Simple g) (e : g x y) : g y x := by
  rw [h.sym y x, e]

theorem Simple.diff (h : Simple g) (e : g x y) : x ≠ y := by
  intro hxy
  rw [hxy,h.loop] at e
  contradiction

theorem near_mem : y ∈ near g x s ↔ y ∈ s ∧ g x y := List.mem_filter

theorem near_sub (g : S → S → Bool) (x : S) (e : t ⊆ s) :
    near g x t ⊆ near g x s := by
  intro i h
  obtain ⟨a,b⟩ := near_mem.mp h
  exact near_mem.mpr ⟨e a,b⟩

theorem near_mono (g : S → S → Bool) (x : S) (n : t.Nodup) (e : t ⊆ s) :
    (near g x t).length ≤ (near g x s).length :=
  (n.sublist List.filter_sublist).length_le_of_subset (near_sub g x e)

theorem near_perm (g : S → S → Bool) (x : S) (e : t.Perm s) :
    (near g x t).length = (near g x s).length :=
  (e.filter _).length_eq

theorem near_pos (e : g x y) :
    near g x (y::s) = y :: near g x s := List.filter_cons_of_pos e

theorem near_neg (e : ¬g x y) :
    near g x (y::s) = near g x s := List.filter_cons_of_neg e

theorem near_here (h : Simple g) (x : S) (s : List S) :
    near g x (x::s) = near g x s := near_neg (by rw [h.loop]; decide)

theorem near_app (g : S → S → Bool) (x : S) (s t : List S) :
    near g x (s++t) = near g x s ++ near g x t := List.filter_append _ _

theorem Thin.sub (h : Thin g s) (n : t.Nodup) (e : t ⊆ s) : Thin g t :=
  fun a b => Nat.le_trans (near_mono _ _ n e) (h a (e b))

theorem Clear.sub (h : Clear g s) (e : t ⊆ s) : Clear g t :=
  fun a i b j c k d l => h a (e i) b (e j) c (e k) d (e l)

theorem Cubic.thin (h : Cubic g s) : Thin g s := fun a e => Nat.le_of_eq (h a e)

theorem Cubic.perm (h : Cubic g s) (e : t.Perm s) : Cubic g t :=
  fun a b => (near_perm _ _ e).trans (h a (e.subset b))

theorem Sapling.fresh (h : Sapling g t) : t.Nodup := by
  induction h with
  | root => simp
  | add _ b _ ih => exact List.nodup_cons.mpr ⟨b,ih⟩

theorem triple (cu : Cubic g s) (a : x ∈ s) (b : t ⊆ s) (n : t.Nodup)
    (l : (near g x t).length ≥ 3) : (near g x t).length = 3 := by
  have k := near_mono g x n b
  rw [cu _ a] at k
  exact Nat.le_antisymm k l

theorem near_nil : near g x t = [] ↔ ∀ a ∈ t, ¬g x a := by
  constructor
  · intro e a i j
    have m := near_mem.mpr ⟨i,j⟩
    rw [e] at m
    contradiction
  intro e
  cases k : near g x t with
  | nil => rfl
  | cons a s =>
    have m : a ∈ near g x t := k ▸ List.mem_cons_self
    obtain ⟨i,j⟩ := near_mem.mp m
    exact False.elim (e _ i j)

theorem ordered_rest [DecidableEq S] (n : s.Nodup) (m : t.Nodup) (h : t ⊆ s) :
    ∃ r, (t ++ r).Perm s := by
  induction t generalizing s with
  | nil => exact ⟨s,List.Perm.refl _⟩
  | cons a t ih =>
    obtain ⟨f,q⟩ := List.nodup_cons.mp m
    have j := h (List.mem_cons_self (a := a))
    have b : t ⊆ s.erase a := by
      intro i k
      have u : i ≠ a := fun l => f (l ▸ k)
      exact (List.mem_erase_of_ne u).mpr (h (List.mem_cons_of_mem _ k))
    obtain ⟨r,d⟩ := ih (n.erase _) q b
    exact ⟨r,List.cons_perm_iff_perm_erase.mpr ⟨j,d⟩⟩

end Xinghan.Marked.Twig
