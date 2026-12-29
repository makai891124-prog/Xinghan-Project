import FifteenMirrorLit

/-!
将每条虚线的同一个读数同时代入所有位置，环因子相乘，再在每个不同的虚线名上恰做一次三点变换，得到原图单次读数。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

variable [DecidableEq E]

def addMarks (d : E → P) (base : E → P) : List E → (E → P)
  | [] => base
  | x::L => bump x (d x) (addMarks d base L)

theorem off_mark (x : E) (t : x∉L) (d base : E → P) :
    addMarks d base L x=base x := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [List.mem_cons,not_or] at t
    rw [addMarks,bump_off t.1,ih t.2]

theorem on_mark (n : L.Nodup) (x : E) (t : x∈L) (d base : E → P) :
    addMarks d base L x=base x+d x := by
  induction L with
  | nil => contradiction
  | cons y L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    by_cases u : x=y
    · subst y
      rw [addMarks,bump_at,off_mark _ a]
    rw [addMarks,bump_off u,ih b ((List.mem_cons.mp t).resolve_left u)]

def slice (e : E) (i : P) (ρ : Row E) : Row E :=
  fun c => if c e=i then ρ c else 0

theorem advance (k : e∉L) (i : P) (ρ : Row E) (b : E → P) :
    inspect (e::L) (put e i b) ρ = inspect L b (slice e i ρ) := by
  have t (c : E → P) : Agree c (put e i b) L ↔ Agree c b L := by
    have q (x : E) (hx : x∈L) := put_off (show x≠e from fun g => k (g ▸ hx)) i b
    exact ⟨fun h x y => (h x y).trans (q x y),fun h x y => (h x y).trans (q x y).symm⟩
  rw [inspect,put_at,on_same t]
  rfl

theorem opening (v : s.Nodup) (a : e∈s) (k : P) (q : E → P) (ρ : Row E) :
    read s ρ (bump e k q) =
    step k (read s (slice e .z ρ) q) (read s (slice e .a ρ) q) (read s (slice e .b ρ) q) := by
  have z := open_one v a (M:=[]) (by simp) k bare q ρ
  simp only [growing (M:=[]) (by simp),inspect] at z
  exact z

theorem projected (v : s.Nodup) (n : L.Nodup) (h : L⊆s) (d q : E → P) (ρ : Row E) :
    read s ρ (addMarks d q L)=read L (fun b => read s (inspect L b ρ) q) d := by
  induction L generalizing ρ with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨k,p⟩ := List.nodup_cons.mp n
    have u := ih p (fun _ t => h (List.mem_cons_of_mem _ t))
    rw [addMarks,opening v (h List.mem_cons_self),read]
    simp only [advance k,←u]

theorem dedup_same (L : List E) (b : E → P) (ρ : Row E) :
    inspect (dedup L) b ρ=inspect L b ρ := by
  apply on_same
  intro c
  simp only [Agree,mem_dedup]

def matching (B : List (List (E × E))) := dedup (wires B)
def values (B : List (List (E × E))) (d : E → P) : Row E :=
  fun f => amount d (tickets f B)
def marked (B : List (List (E × E))) (d b : E → P) :=
  addMarks b (paint d (chairs B)) (matching B)

theorem match_sub (B : List (List (E × E))) : matching B ⊆ names (web B) :=
  fun _ h => (reg ..).mpr (.inr ((mem_dedup ..).mp h))

theorem forward_formula (l : Layout B) (d b : E → P) :
    score (web B) (marked B d b)=read (matching B) (values B d) b := by
  unfold score Z marked
  have n : (matching B).Nodup := dedup_nodup _
  rw [projected (names_nodup _) n (match_sub B)]
  simp only [matching,dedup_same,exact_factor l]
  rfl

theorem agree_values (B : List (List (E × E))) (f d : E → P) :
    values B d (mask (matching B) f)=values B d f := by
  have h : Agree (mask (matching B) f) f (wires B) := by
    intro x u
    simp [mask,matching,u]
  simp only [values,records_eq h]

end Xinghan.Marked.Mirror
