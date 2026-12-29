import FifteenMirrorControl

/-!
用环的十七种作用直接计算并寻找补法。算法输入只有边名与循环次序。完备性由不带规模上限的证明给出，最坏的计算量仍可随虚线数指数增加。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

variable [DecidableEq E]

def oracle (B : List (List (E × E))) (d b : E → P) :=
  read (matching B) (values B d) b

def pick (B : List (List (E × E))) (d : E → P) :=
  (pool (matching B)).find? (fun b => decide (oracle B d b=1))

def solve (B : List (List (E × E))) :=
  (pick B (standard B)).map (marked B (standard B))

theorem choice (l : Layout B) (h : pick B d=some b) :
    score (web B) (marked B d b)=1 := by
  rw [forward_formula l]
  unfold pick at h
  have t := List.find?_some h
  exact of_decide_eq_true t

theorem appears (l : Layout B) (d : E → P) :
    (∃ b, pick B d=some b) ↔ ∃ f, Safe f B ∧ Ready B f d := by
  rw [←window l]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,choice l h⟩
  rintro ⟨b,h⟩
  rw [forward_formula l] at h
  cases z : pick B d with
  | some w => exact ⟨w,rfl⟩
  | none =>
    have eq : oracle B d (mask (matching B) b)=1 := by
      unfold oracle
      rw [read_congr _ _ (t:=b) (fun x hx => by simp [mask,hx]),h]
    have t := List.find?_eq_none.mp z _ (pool_complete _ b)
    simp [eq] at t

theorem output_ok (l : Layout B) (h : solve B=some d) :
    score (web B) d=1 ∧ ∀ x ∈ ribs B, d x=standard B x := by
  obtain ⟨b,t,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨choice l t,held l b⟩

theorem solves_exactly (l : Layout B) :
    (∃ d, solve B=some d) ↔ ∃ d, score (web B) d=1 := by
  rw [←preserve_all l (covers B),window l,←appears l]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨b,t,_⟩ := Option.map_eq_some_iff.mp h
    exact ⟨b,t⟩
  rintro ⟨b,h⟩
  exact ⟨marked _ _ b,by rw [solve,h]; rfl⟩

theorem original (l : Layout B) :
    (∃ d, solve B=some d) ↔ ∃ f, Proper (web B) f := by
  rw [solves_exactly l,restore l]
  exact ⟨fun ⟨_,t⟩ => by obtain ⟨g,_,v⟩ := (feasible l).mp t; exact ⟨g,v⟩,
    fun ⟨g,t⟩ => ⟨g,from_web t⟩⟩

theorem zero_baseline (l : Layout B) :
    (∃ b, pick B bare=some b) ↔
      ∃ f, Safe f B ∧ ∀ e m A, ((e,m)::A)∈B → ((e,m)::A).length%2=0 → ¬level f m A := by
  rw [appears l]
  simp [Ready,bare]

end Xinghan.Marked.Mirror
