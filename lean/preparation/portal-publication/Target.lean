import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n : ℕ), 3 ≤ n →
    let Cuts := Finset (Finset (Fin n))
    let Atom := Equiv.Perm (Fin n)
    let flag : Atom → Cuts := fun p =>
      ((Finset.range n).erase 0).image fun i =>
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val < i).image fun j => p j
    ∀ (x : Option Cuts),
      (∀ C, x = some C →
        (∀ c ∈ C, 0 < c.card ∧ c.card < n) ∧
        (∀ c ∈ C, ∀ d ∈ C, c ⊆ d ∨ d ⊆ c)) →
      let atoms : Finset Atom :=
        match x with
        | none => ∅
        | some C => Finset.univ.filter fun p => C ⊆ flag p
      let generates : Finset Atom → Prop := fun A =>
        match x with
        | none => A = ∅
        | some C =>
          A.Nonempty ∧ ∀ c : Finset (Fin n), c ∈ C ↔ ∀ p ∈ A, c ∈ flag p
      let irredundant : Finset Atom → Prop := fun A =>
        A ⊆ atoms ∧ generates A ∧
          ∀ B : Finset Atom, B ⊂ A → ¬ generates B
      let covers : Finset (Finset Atom) → Prop := fun F =>
        (∀ A ∈ F, irredundant A) ∧ ∀ p ∈ atoms, ∃ A ∈ F, p ∈ A
      let generatorCount : Finset Atom → ℕ := fun T =>
        (T.powerset.filter fun A =>
          generates A ∧ ∀ p ∈ A, ¬ generates (A.erase p)).card
      let orderedCoverCount : ℕ → ℤ := fun k =>
        atoms.powerset.sum fun T =>
          (-1 : ℤ) ^ (atoms.card - T.card) * (generatorCount T : ℤ) ^ k
      let answer : ℕ :=
        (Finset.range atoms.card).sum fun k =>
          if orderedCoverCount k = 0 then 1 else 0
      IsLeast { k : ℕ | ∃ F : Finset (Finset Atom), covers F ∧ F.card = k } answer
