import FifteenMirrorNames

/-!
把不同环的自由起点装回同一张网。只能改本环的实线，前后两端和所有其他环所读到的虚线值都保持不动。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}

def Possible (D : List (E × Mark)) (want : E → P → Prop) := ∀ p ∈ D,
    ∃ i, want p.1 i ∧ act p.2 i=some i

def Wish (B : List (List (E × E))) (want : E → P → Prop) (g : E → P) :=
  ∀ x∈chairs B, want x (g x)

theorem free (f : E → P) (B : List (List (E × E))) :
    Possible (tickets f B) (fun _ _ => True) ↔ Safe f B := by
  induction B with
  | nil => simp [Safe,Possible,tickets]
  | cons A B ih =>
    have e : Safe f (A::B) ↔ Returns (letters f A) ∧ Safe f B := by simp [Safe]
    rw [e]
    cases A with
    | nil => exact ih.trans (and_iff_right (show Returns (letters f []) from ⟨.z,rfl⟩)).symm
    | cons p A =>
      obtain ⟨x,y⟩ := p
      rw [←ih,tickets]
      simp [Possible,Returns,record_eq]

theorem requiring : Possible D (fun x i => i=g x) ↔ accept D g := by
  simp [Possible,accept]

variable [DecidableEq E]

theorem assemble (q : E → P → Prop) (l : Layout B) (a : Possible (tickets f B) q) :
    ∃ g : E → P, (∀ x, x∉ribs B → g x=f x) ∧
      Wish B q g ∧ Proper (web B) g := by
  induction B with
  | nil =>
    exact ⟨f,fun _ _ => rfl,by simp [Wish,chairs,tickets],by simp [Proper,web]⟩
  | cons A B ih =>
    cases A with
    | nil => exact ih (save l) a
    | cons v A =>
      obtain ⟨e,m⟩ := v
      let L := (e,m)::A
      have t : Possible (tickets f B) q := fun p h => a p (List.mem_cons_of_mem _ h)
      obtain ⟨g,u,b,p⟩ := ih (save l) t
      obtain ⟨n,_,r,sep,back⟩ := layout_cons.mp l
      obtain ⟨i,h,s⟩ := a (e,record (letters f L)) List.mem_cons_self
      have k : Agree g f (pins L) :=
        fun x hx => u x (fun o => back x o (List.mem_append_left _ hx))
      have z : run (letters g L) i=some i := by
        rw [same_rim k,←record_eq]
        exact s
      obtain ⟨d,w,y,pass⟩ := route n (fun x hx v => sep x hx (List.mem_append_left _ v)) z
      change d e=i at y
      have inL : Proper (loop L) d := (line_at L d e).mpr (y.symm ▸ pass)
      have inR : Agree g d (ribs B) := fun x hx => (w x (fun z => r _ z hx)).symm
      have rest : Proper (web B) d := keep_web inR (fun x hx =>
        (w x (fun z => sep _ z (List.mem_append_right _ hx))).symm) p
      refine ⟨d,?_,?_,?_⟩
      · intro x hx
        have j : x∉rim L ∧ x∉ribs B := not_or.mp (fun o => hx (List.mem_append.mpr o))
        exact (w x j.1).trans (u x j.2)
      · intro x hx
        change x∈e::chairs B at hx
        rcases List.mem_cons.mp hx with rfl|o
        · rw [y]
          exact h
        rw [←inR _ (chairs_in B o)]
        exact b x o
      intro v hv
      change v∈loop L++web B at hv
      exact (List.mem_append.mp hv).elim (inL v) (rest v)

theorem feasible (l : Layout B) : Safe f B ↔
    ∃ g, Agree g f (wires B) ∧ Proper (web B) g := by
  constructor
  · intro h
    obtain ⟨g,t,_,a⟩ := assemble _ l ((free _ _).mpr h)
    exact ⟨g,fun x u => t _ (fun k => l.2 x k u),a⟩
  rintro ⟨g,a,b⟩
  exact preserve a b

theorem restore (l : Layout B) : (∃ d, score (web B) d=1) ↔ ∃ f, Safe f B := by
  have eq := marked_iff _ (names_nodup (web B)) _ (names_cover (web B))
  constructor
  · rintro ⟨d,w⟩
    obtain ⟨g,t⟩ := eq.mp ⟨d,by change score (web B) d≠0; rw [w]; exact one_nz⟩
    exact ⟨g,from_web t⟩
  rintro ⟨f,a⟩
  obtain ⟨g,_,p⟩ := (feasible l).mp a
  obtain ⟨d,h⟩ := eq.mpr ⟨g,p⟩
  exact ⟨d,(bit_ne (Z_bit _ (names_nodup _) _ (names_cover _) _)).mp h⟩

end Xinghan.Marked.Mirror
