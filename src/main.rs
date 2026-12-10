use std::process::ExitCode;

fn main() -> ExitCode {
    let code = migraft::cli::run(
        std::env::args_os().collect(),
        &mut std::io::stdin().lock(),
        &mut std::io::stdout().lock(),
        &mut std::io::stderr().lock(),
    );
    ExitCode::from(code)
}
