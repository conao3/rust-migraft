mod ast;
pub mod cli;
pub mod error;
pub mod model;
pub mod output;
pub mod parser;
pub mod plan;
pub mod render;

pub use error::Error;
pub use plan::{Plan, Step, compute_diff, plan_between};

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
